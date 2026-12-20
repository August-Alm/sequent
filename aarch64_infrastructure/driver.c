#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <stdatomic.h>
#include <pthread.h>
#include <unistd.h>
#include <sys/mman.h>

struct ret_val_mem {
  void* mem;
  long val;
};

// The main of the program: it takes no parameters
struct ret_val_mem asm_main0(void *heap);

// Allocations that the first thread did not give back. A thread of the
// pool of Par counts for itself, here: a count that many threads write to
// all the time makes them wait for each other.
static long live_allocations = 0;
static _Thread_local long* own_allocations = NULL;

// The arguments of the program, with its name first
static int arguments = 0;
static char** argument = NULL;

int64_t seq_argc(void) {
  return arguments;
}

// The number of bytes of argument i, or -1 if there is none
int64_t seq_argv_size(int64_t i) {
  return i >= 0 && i < arguments ? (int64_t)strlen(argument[i]) : -1;
}

// The bytes of argument i go to that address
int64_t seq_argv_copy(int64_t i, int64_t address) {
  if (i >= 0 && i < arguments)
    memcpy((void*)address, argument[i], strlen(argument[i]));
  return 0;
}

// What compiled code calls for Unsafe.words: the address of that many
// words, all 0
int64_t seq_alloc(int64_t words) {
  if (words < 0) {
    fprintf(stderr, "negative size of an allocation\n");
    exit(1);
  }
  void* address = calloc(words > 0 ? (size_t)words : 1, 8);
  if (address == NULL) {
    fprintf(stderr, "out of memory\n");
    exit(1);
  }
  if (own_allocations != NULL) (*own_allocations)++; else live_allocations++;
  return (int64_t)address;
}

int64_t seq_free(int64_t address) {
  free((void*)address);
  if (own_allocations != NULL) (*own_allocations)--; else live_allocations--;
  return 0;
}

// Ends the program with that status, or 1 if it is none that says failure
void seq_abort(int64_t code) {
  fprintf(stderr, "aborted with code %lld\n", (long long)code);
  exit(code >= 1 && code <= 255 ? (int)code : 1);
}

// Threads. Compiled code has its blocks in three lists, which it keeps in
// registers: every thread has lists of its own, in memory of its own. A
// block may end up in the list of another thread than the one that made
// it: a job gives back the blocks of a value that another job made. So
// the memory is never given back. The lists of a thread that sleeps wait
// for the next one that wakes, with the blocks in them. A thread that
// only makes blocks, for threads that give them back, would take new
// memory for ever while the blocks pile up with the others: so a thread
// leaves the blocks that it has beyond some for whichever thread runs out
// first (give_surplus), and compiled code asks for such blocks before it
// takes memory that was never used (seq_blocks).
struct blocks {
  void* heap;
  void* free;
  void* closures;
  struct blocks* next;
};

// The entry of the compiled code for a job: it calls the function with
// these lists in the registers, and leaves the lists as they are then
int64_t asm_thread(struct blocks* lists, int64_t block, int64_t code,
                   int64_t argument);

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
// The lists that no thread has, the oldest first
static struct blocks* idle = NULL;
static struct blocks* idle_last = NULL;
// How many threads run jobs: as many as there are processors, or as
// SEQ_THREADS says
static long processors = 1;

static void fail(const char* what) {
  fprintf(stderr, "%s\n", what);
  exit(1);
}

// New lists: one block, and behind it memory that was never used, with a
// page after it that cannot be written. The compiled code takes a block
// whose first word is 0 as the start of such memory; it only has to begin
// behind the first block.
static struct blocks* new_blocks(void) {
  size_t size = (size_t)1 << 30;
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  char* memory = mmap(NULL, size + page, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANON, -1, 0);
  struct blocks* lists = malloc(sizeof *lists);
  if (memory == MAP_FAILED || lists == NULL
      || mprotect(memory + size, page, PROT_NONE) != 0)
    fail("out of memory: no blocks for a thread");
  lists->heap = memory;
  lists->free = memory + page;
  lists->closures = NULL;
  return lists;
}

// The lists that waited longest, or else new ones
static struct blocks* take_blocks(void) {
  pthread_mutex_lock(&lock);
  struct blocks* lists = idle;
  if (lists != NULL) idle = lists->next;
  pthread_mutex_unlock(&lock);
  return lists != NULL ? lists : new_blocks();
}

static void give_blocks(struct blocks* lists) {
  pthread_mutex_lock(&lock);
  lists->next = NULL;
  if (idle == NULL) idle = lists; else idle_last->next = lists;
  idle_last = lists;
  pthread_mutex_unlock(&lock);
}

// Blocks that threads gave back and left for others: lists of them, each
// through the first words of its blocks and with 0 at its end
static void*** given = NULL;
static size_t given_count = 0;
static size_t given_room = 0;
// The size of a block, once compiled code has said it
static atomic_long block_bytes = 0;

static void give(void** blocks) {
  pthread_mutex_lock(&lock);
  if (given_count == given_room) {
    given_room = given_room == 0 ? 64 : 2 * given_room;
    given = realloc(given, given_room * sizeof *given);
    if (given == NULL) fail("out of memory: no room for blocks");
  }
  given[given_count++] = blocks;
  pthread_mutex_unlock(&lock);
}

// A list of blocks for a thread whose own have run out, or NULL: one that
// was given, or else what lists that wait have after their first block
static void** take_given(void) {
  void** blocks = NULL;
  pthread_mutex_lock(&lock);
  if (given_count > 0) blocks = given[--given_count];
  for (struct blocks* lists = idle; lists != NULL && blocks == NULL;
       lists = lists->next) {
    void** first = lists->heap;
    if (first != NULL && *first != NULL) {
      blocks = *first;
      *first = NULL;
    } else if (lists->closures != NULL) {
      blocks = lists->closures;
      lists->closures = NULL;
    }
  }
  pthread_mutex_unlock(&lock);
  return blocks;
}

// What compiled code calls where its lists have run out, with the start
// of the memory that was never used: the next block to take and the
// blocks to erase, as it has them in its registers. Blocks that another
// thread left come first, and the memory stays where it is, as the end
// of the blocks to erase. Else the first blocks of the memory, several
// at once: a call for each would cost more than the block.
struct lists_start { int64_t heap; int64_t free; };
enum { new_blocks_at_once = 64 };

struct lists_start seq_blocks(int64_t unused, int64_t bytes) {
  block_bytes = bytes;
  void** left = take_given();
  if (left != NULL) return (struct lists_start){ (int64_t)left, unused };
  for (int i = 0; i + 1 < new_blocks_at_once; i++)
    *(int64_t*)(unused + i * bytes) = unused + (i + 1) * bytes;
  return (struct lists_start){ unused, unused + new_blocks_at_once * bytes };
}

// No block is reached from two threads: the counts of the blocks are not
// changed in one step. So a value goes to another thread with blocks of
// its own. A block as compiled code has it: the count, which is the
// number of names beyond the first, then a word, then fields of two words
// each. The first word of a field is a block or 0.

// A block from the lists, taken as compiled code takes one. Where the
// blocks that were given back run out, the next one that is still to
// erase is taken, and what it holds loses a name; before memory that was
// never used, blocks that another thread left.
static int64_t* take_block(struct blocks* lists, int words) {
  int64_t* block = lists->heap;
  lists->heap = (void*)block[0];
  if (lists->heap == NULL) {
    lists->heap = lists->closures;
    lists->closures = NULL;
  }
  if (lists->heap == NULL) {
    int64_t* next = lists->free;
    lists->heap = next;
    lists->free = (void*)next[0];
    if (lists->free == NULL) {
      void** left = take_given();
      if (left == NULL) lists->free = next + words;
      else {
        lists->heap = left;
        lists->free = next;
      }
    } else {
      next[0] = 0;
      for (int k = words - 2; k >= 2; k -= 2) {
        int64_t* held = (int64_t*)next[k];
        if (held == NULL) continue;
        if (held[0] != 0) held[0]--;
        else { held[0] = (int64_t)lists->free; lists->free = held; }
      }
    }
  }
  block[0] = 0;
  return block;
}

// The first word of a field that is still to look at; owned: the name
// there goes with the value, it is not in a copy of a block
struct field { int64_t* at; int owned; };

// The copies of the blocks that have other names: a block that is
// reached twice is copied once
struct copies { int64_t** of; int64_t** copy; size_t room; size_t used; };

static size_t place(const struct copies* copies, const int64_t* block) {
  size_t i = ((uintptr_t)block >> 3) * 0x9E3779B97F4A7C15u;
  for (i &= copies->room - 1; copies->of[i] != NULL && copies->of[i] != block;
       i = (i + 1) & (copies->room - 1));
  return i;
}

static void remember(struct copies* copies, int64_t* block, int64_t* copy) {
  if (2 * copies->used >= copies->room) {
    struct copies old = *copies;
    copies->room = old.room == 0 ? 64 : 2 * old.room;
    copies->of = calloc(copies->room, sizeof *copies->of);
    copies->copy = calloc(copies->room, sizeof *copies->copy);
    if (copies->of == NULL || copies->copy == NULL)
      fail("out of memory: no copy for a thread");
    for (size_t i = 0; i < old.room; i++)
      if (old.of[i] != NULL) {
        size_t to = place(copies, old.of[i]);
        copies->of[to] = old.of[i];
        copies->copy[to] = old.copy[i];
      }
    free(old.of);
    free(old.copy);
  }
  size_t to = place(copies, block);
  copies->of[to] = block;
  copies->copy[to] = copy;
  copies->used++;
}

// Makes what the field at the address holds the caller's own. A block
// with one name goes as it is, and so on with what it holds. A block with
// other names stays, with one name less, and the caller gets a copy from
// the lists: of that block and of everything below it.
static void make_own(int64_t* address, struct blocks* lists, int fields) {
  int words = 2 + 2 * fields;
  size_t room = 64, pending = 0;
  struct field* fields_left = malloc(room * sizeof *fields_left);
  struct copies copies = { NULL, NULL, 0, 0 };
  if (fields_left == NULL) fail("out of memory: no copy for a thread");
  if (*address != 0) fields_left[pending++] = (struct field){ address, 1 };
  while (pending > 0) {
    struct field field = fields_left[--pending];
    int64_t* block = (int64_t*)*field.at;
    if (pending + fields > room) {
      room *= 2;
      fields_left = realloc(fields_left, room * sizeof *fields_left);
      if (fields_left == NULL) fail("out of memory: no copy for a thread");
    }
    if (field.owned && block[0] == 0) {
      for (int k = 2; k < words; k += 2)
        if (block[k] != 0)
          fields_left[pending++] = (struct field){ block + k, 1 };
      continue;
    }
    int64_t* copy = NULL;
    if (block[0] != 0 && copies.room != 0) {
      size_t i = place(&copies, block);
      if (copies.of[i] == block) copy = copies.copy[i];
    }
    if (copy != NULL) copy[0]++;
    else {
      copy = take_block(lists, words);
      memcpy(copy + 1, block + 1, (words - 1) * sizeof *copy);
      if (block[0] != 0) remember(&copies, block, copy);
      for (int k = 2; k < words; k += 2)
        if (copy[k] != 0)
          fields_left[pending++] = (struct field){ copy + k, 0 };
    }
    if (field.owned) block[0]--;
    *field.at = (int64_t)copy;
  }
  free(fields_left);
  free(copies.of);
  free(copies.copy);
}

// The blocks of a list of blocks to erase, and of all that only they
// hold, as a list of blocks that were given back: what compiled code does
// one block at a time when it takes them
static void** erased(void** to_erase) {
  int words = (int)(block_bytes / 8);
  void** done = NULL;
  while (to_erase != NULL) {
    int64_t* block = (int64_t*)to_erase;
    to_erase = (void**)block[0];
    for (int k = words - 2; k >= 2; k -= 2) {
      int64_t* held = (int64_t*)block[k];
      if (held == NULL) continue;
      if (held[0] != 0) held[0]--;
      else {
        held[0] = (int64_t)to_erase;
        to_erase = (void**)held;
      }
    }
    block[0] = (int64_t)done;
    done = (void**)block;
  }
  return done;
}

// What a thread keeps: so many of the blocks that were given back, and so
// many of those to erase. A few more are not worth giving. A thread gives
// after so many jobs, or values made its own.
enum { kept_blocks = 128, few_blocks = 32, jobs_between_gifts = 8 };

// Leaves the blocks that the lists have beyond those for other threads:
// the blocks that were given back, with those that closures gave back,
// and the blocks to erase, erased. The first word of a block in a list
// is the next one; the last of those to erase is the memory that was
// never used.
static void give_surplus(struct blocks* lists) {
  void** kept = lists->heap;
  for (long n = 1; kept != NULL && n < kept_blocks; n++) kept = *kept;
  if (kept != NULL) {
    void** more = *kept;
    long n = 0;
    for (void** b = more; b != NULL && n < few_blocks; b = *b) n++;
    if (n == few_blocks) {
      *kept = NULL;
      give(more);
    }
    if (lists->closures != NULL) {
      give(lists->closures);
      lists->closures = NULL;
    }
  }
  void** last_kept = NULL;
  void** more = lists->free;
  for (long n = 0; *more != NULL && n < few_blocks; n++) {
    last_kept = more;
    more = *more;
  }
  if (*more != NULL && block_bytes != 0) {
    void** last = more;
    void** unused = *last;
    while (*unused != NULL) {
      last = unused;
      unused = *last;
    }
    *last_kept = unused;
    *last = NULL;
    give(erased(more));
  }
}

// What compiled code calls for Unsafe.own, with its lists in the three
// words after the two of a value at the address: the value is made the
// caller's own, as make_own does it, so that it can go to another thread;
// fields is the number of fields of a block. The lists are at hand here:
// every few calls, the blocks that they have beyond some are left for
// other threads.
int64_t seq_own(int64_t address, int64_t fields) {
  static _Thread_local unsigned long calls = 0;
  struct blocks* lists = (struct blocks*)(address + 16);
  make_own((int64_t*)address, lists, (int)fields);
  if (++calls % jobs_between_gifts == 0) give_surplus(lists);
  return 0;
}

// Computations of Par. A job is a function of type int -o int with its
// argument; the jobs wait in queues, and a fixed number of threads run
// them, each with lists of blocks of its own. A job that has to wait for
// a value ends, and leaves in the cell what goes on once the value is
// there: that is a job again.

// What many threads write to all the time is alone in the part of memory
// that the processors pass around as one
enum { cache_line = 128 };

// What Par.run waits for: its jobs that wait in a queue or run
struct run { _Alignas(cache_line) atomic_long active; };

struct job {
  int64_t block;
  int64_t code;
  int64_t argument;
  struct run* run;
};

// A queue of jobs, in a ring of room places from first on. The count is
// also read without the lock.
struct jobs {
  _Alignas(cache_line) pthread_mutex_t lock;
  struct job* at;
  size_t first;
  _Atomic size_t count;
  size_t room;
  // Of the thread of the queue: see live_allocations
  long allocations;
};

// Each thread of the pool has a queue: it puts its jobs there and takes
// the newest first; another thread takes the oldest. A thread that is not
// of the pool (one in Par.run) uses the queue for all.
static struct jobs for_all = { .lock = PTHREAD_MUTEX_INITIALIZER };
static struct jobs* queues = NULL;
static long pool = 0;
static pthread_once_t pool_started = PTHREAD_ONCE_INIT;
static _Thread_local struct jobs* mine = NULL;
// The run of the job that this thread runs
static _Thread_local struct run* current = NULL;
// Threads that sleep until there is a job or until a run is done, and
// threads that are awake and look for a job
static atomic_long sleepers = 0;
static atomic_long searching = 0;
static pthread_mutex_t sleep_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t wake = PTHREAD_COND_INITIALIZER;

static void put_job(struct jobs* jobs, struct job job) {
  pthread_mutex_lock(&jobs->lock);
  size_t count = jobs->count;
  if (count == jobs->room) {
    size_t room = jobs->room == 0 ? 64 : 2 * jobs->room;
    struct job* at = malloc(room * sizeof *at);
    if (at == NULL) fail("out of memory: no room for a job");
    for (size_t i = 0; i < count; i++)
      at[i] = jobs->at[(jobs->first + i) % jobs->room];
    free(jobs->at);
    jobs->at = at;
    jobs->first = 0;
    jobs->room = room;
  }
  jobs->at[(jobs->first + count) % jobs->room] = job;
  jobs->count = count + 1;
  pthread_mutex_unlock(&jobs->lock);
}

// own: of this thread, which takes its newest job. Else the oldest, and
// only if the queue is free right now: its thread uses it all the time.
static int take_job(struct jobs* jobs, int own, struct job* job) {
  if (jobs->count == 0) return 0;
  if (own) pthread_mutex_lock(&jobs->lock);
  else if (pthread_mutex_trylock(&jobs->lock) != 0) return 0;
  size_t count = jobs->count;
  if (count > 0) {
    count--;
    if (own) *job = jobs->at[(jobs->first + count) % jobs->room];
    else {
      *job = jobs->at[jobs->first];
      jobs->first = (jobs->first + 1) % jobs->room;
    }
    jobs->count = count;
    pthread_mutex_unlock(&jobs->lock);
    return 1;
  }
  pthread_mutex_unlock(&jobs->lock);
  return 0;
}

// A job for this thread: its own newest, or the oldest of the others,
// from the queue first where it found one the last time
static int next_job(struct job* job) {
  static _Thread_local unsigned long turn = 0;
  if ((mine != NULL && take_job(mine, 1, job))
      || take_job(&for_all, mine == NULL, job))
    return 1;
  for (long i = 0; i < pool; i++) {
    struct jobs* other = &queues[(turn + i) % pool];
    if (other != mine && take_job(other, 0, job)) {
      turn += i;
      return 1;
    }
  }
  turn++;
  return 0;
}

static int any_job(void) {
  if (for_all.count > 0) return 1;
  for (long i = 0; i < pool; i++)
    if (queues[i].count > 0) return 1;
  return 0;
}

static void wake_one(void) {
  pthread_mutex_lock(&sleep_lock);
  pthread_cond_signal(&wake);
  pthread_mutex_unlock(&sleep_lock);
}

// A sleeper is woken only if no thread looks for a job already: to wake
// one costs more than most jobs. A thread that goes to sleep says so
// first and looks for jobs then; this puts the job first and looks for
// sleepers then. So one sees the other.
static void queue_job(struct job job) {
  put_job(mine != NULL ? mine : &for_all, job);
  if (searching == 0 && sleepers > 0) wake_one();
}

// Runs jobs: for ever, or until all jobs of a run are done. A thread
// leaves its lists to the others while it sleeps, and every few jobs the
// blocks that it has beyond some.
static void work(struct run* until) {
  struct blocks* lists = take_blocks();
  unsigned long jobs = 0;
  while (until == NULL || until->active != 0) {
    struct job job;
    int found = next_job(&job);
    if (!found) {
      // To sleep and to be woken costs more than to look again for a while
      searching++;
      for (int look = 0; !found && look < 1000
                         && (until == NULL || until->active != 0); look++)
        found = next_job(&job);
      // The last one that looked has a job now: one more looks for the next
      if (atomic_fetch_sub(&searching, 1) == 1 && found && sleepers > 0
          && any_job())
        wake_one();
    }
    if (found) {
      if (++jobs % jobs_between_gifts == 0) give_surplus(lists);
      struct run* outer = current;
      current = job.run;
      asm_thread(lists, job.block, job.code, job.argument);
      current = outer;
      if (atomic_fetch_sub(&job.run->active, 1) == 1) {
        pthread_mutex_lock(&sleep_lock);
        pthread_cond_broadcast(&wake);
        pthread_mutex_unlock(&sleep_lock);
      }
    } else {
      give_blocks(lists);
      pthread_mutex_lock(&sleep_lock);
      sleepers++;
      while (!any_job() && (until == NULL || until->active != 0))
        pthread_cond_wait(&wake, &sleep_lock);
      sleepers--;
      pthread_mutex_unlock(&sleep_lock);
      lists = take_blocks();
    }
  }
  give_blocks(lists);
}

static void* work_for_ever(void* jobs) {
  mine = jobs;
  own_allocations = &mine->allocations;
  work(NULL);
  return NULL;
}

// One thread less than there are processors: the thread in Par.run works
// too
static void start_pool(void) {
  long threads = processors > 1 ? processors - 1 : 0;
  void* memory;
  size_t size = (size_t)(threads > 0 ? threads : 1) * sizeof *queues;
  if (posix_memalign(&memory, cache_line, size) != 0)
    fail("out of memory: no threads for Par");
  memset(memory, 0, size);
  queues = memory;
  for (long i = 0; i < threads; i++)
    pthread_mutex_init(&queues[i].lock, NULL);
  pool = threads;
  pthread_attr_t attributes;
  pthread_attr_init(&attributes);
  pthread_attr_setstacksize(&attributes, (size_t)8 << 20);
  pthread_attr_setdetachstate(&attributes, PTHREAD_CREATE_DETACHED);
  for (long i = 0; i < threads; i++) {
    pthread_t thread;
    if (pthread_create(&thread, &attributes, work_for_ever, &queues[i]) != 0)
      fail("no thread for Par");
  }
  pthread_attr_destroy(&attributes);
}

// What Par.run calls: the function at the address is the first job. This
// thread runs jobs too, until none of the run is left. By then the third
// word at result is not 0, or else a job waits for a value that no job
// is left to put.
int64_t seq_par_run(int64_t address, int64_t result) {
  pthread_once(&pool_started, start_pool);
  struct run run;
  atomic_init(&run.active, 1);
  int64_t* function = (int64_t*)address;
  queue_job((struct job){ function[0], function[1], address, &run });
  work(&run);
  if (((int64_t*)result)[2] == 0)
    fail("a computation waits for a value that is never put");
  return 0;
}

// What Par.fork calls: the function at the address is a job of the run
// that the job of this thread is of
int64_t seq_par_fork(int64_t address) {
  int64_t* function = (int64_t*)address;
  current->active++;
  queue_job((struct job){ function[0], function[1], address, current });
  return 0;
}

// A cell: a value that one job puts and one job gets. Its words: whether
// the value is there or a job waits for it, the run of that job, the two
// words of what goes on with the value, the two words of the value.
enum { cell_empty, cell_waited_for, cell_full };

// What Par.get calls first: whether the value is there. The words of the
// value are read after this, in this order.
int64_t seq_par_full(int64_t address) {
  return atomic_load((_Atomic int64_t*)address) == cell_full;
}

// What Par.get calls when the value is not there, with what goes on in
// the cell: 1 if the job waits now. It ends then, and must not touch the
// cell again: what goes on may run at once, in another thread. 0 if the
// value has come meanwhile.
int64_t seq_par_wait(int64_t address) {
  int64_t* cell = (int64_t*)address;
  int64_t empty = cell_empty;
  cell[1] = (int64_t)current;
  return atomic_compare_exchange_strong((_Atomic int64_t*)cell, &empty,
                                        cell_waited_for);
}

// What Par.put calls, with the value in the cell: a job that waits for it
// goes on, as a job of its run
int64_t seq_par_put(int64_t address) {
  int64_t* cell = (int64_t*)address;
  if (atomic_exchange((_Atomic int64_t*)cell, cell_full) == cell_waited_for) {
    struct run* run = (struct run*)cell[1];
    run->active++;
    queue_job((struct job){ cell[2], cell[3], address, run });
  }
  return 0;
}

int main(int argc, char *argv[]) {
  // Pages that the program does not write to take no memory
  long heapsize = 1024L * 1024 * 1024;
  void* heap = calloc(heapsize, sizeof(void));
  if (heap == NULL) {
    fprintf(stderr, "out of memory: no heap of %ld bytes\n", heapsize);
    exit(1);
  }
  arguments = argc;
  argument = argv;
  const char* threads = getenv("SEQ_THREADS");
  processors = threads != NULL ? atol(threads) : sysconf(_SC_NPROCESSORS_ONLN);
  struct ret_val_mem val_mem = asm_main0(heap);
  printf("%li\n", val_mem.val);
  free(heap);
  // No job runs now: the threads of the pool do not count any more
  long live = live_allocations;
  for (long i = 0; i < pool; i++) live += queues[i].allocations;
  if (live != 0)
    fprintf(stderr, "%li allocations were not released\n", live);
  return 0;
}
