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

// Allocations that were not given back, of all threads
static atomic_long live_allocations = 0;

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
  live_allocations++;
  return (int64_t)address;
}

int64_t seq_free(int64_t address) {
  free((void*)address);
  live_allocations--;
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
// it: a thread gives the block of its function back, which the one that
// started it made. So the memory is never given back. The lists of a
// thread that is done wait for the next one that starts, with the blocks
// in them. A thread that only makes blocks, for threads that give them
// back, would never take one again: so a thread that joins another one and
// has few blocks left goes on with lists that wait and have enough, and
// leaves its own.
struct blocks {
  void* heap;
  void* free;
  void* closures;
  struct blocks* next;
};

// What stands for a thread. First the three words where compiled code
// leaves its lists for seq_join and finds lists after it. Then the result
// of the function once it is done, and the function of type int -o int as
// its block and its code, and the argument.
// Not every one is a thread of the system: see seq_fork.
struct task {
  struct blocks lists;
  int64_t result;
  pthread_t thread;
  int threaded;
  int64_t block;
  int64_t code;
  int64_t argument;
};

// The entry of the compiled code for a thread: it calls the function with
// these lists in the registers, and leaves the lists as they are then
int64_t asm_thread(struct blocks* lists, int64_t block, int64_t code,
                   int64_t argument);

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;
// The lists that no thread has, the oldest first
static struct blocks* idle = NULL;
static struct blocks* idle_last = NULL;
// The threads that run, the first one among them: not one that waits in
// seq_join. No more than there are processors, or than SEQ_THREADS says.
static long running = 1;
static long processors = 1;
// Threads that were not joined
static atomic_long live_threads = 0;

static void fail(const char* what) {
  fprintf(stderr, "%s\n", what);
  exit(1);
}

// The lists that waited longest, or else new ones: one block, and behind
// it memory that was never used, with a page after it that cannot be
// written. The compiled code takes a block whose first word is 0 as the
// start of such memory; it only has to begin behind the first block.
static struct blocks* take_blocks(void) {
  pthread_mutex_lock(&lock);
  struct blocks* lists = idle;
  if (lists != NULL) idle = lists->next;
  pthread_mutex_unlock(&lock);
  if (lists != NULL) return lists;
  size_t size = (size_t)1 << 30;
  size_t page = (size_t)sysconf(_SC_PAGESIZE);
  char* memory = mmap(NULL, size + page, PROT_READ | PROT_WRITE,
                      MAP_PRIVATE | MAP_ANON, -1, 0);
  lists = malloc(sizeof *lists);
  if (memory == MAP_FAILED || lists == NULL
      || mprotect(memory + size, page, PROT_NONE) != 0)
    fail("out of memory: no blocks for a thread");
  lists->heap = memory;
  lists->free = memory + page;
  lists->closures = NULL;
  return lists;
}

static void give_blocks(struct blocks* lists) {
  pthread_mutex_lock(&lock);
  lists->next = NULL;
  if (idle == NULL) idle = lists; else idle_last->next = lists;
  idle_last = lists;
  pthread_mutex_unlock(&lock);
}

static void run(struct task* task) {
  struct blocks* lists = take_blocks();
  task->result = asm_thread(lists, task->block, task->code, task->argument);
  give_blocks(lists);
}

static void* run_thread(void* task) {
  run(task);
  pthread_mutex_lock(&lock);
  running--;
  pthread_mutex_unlock(&lock);
  return NULL;
}

// What compiled code calls for Unsafe.fork: at the address are the two
// words of a function of type int -o int. A thread runs it on the address,
// if fewer threads run than there are processors. Else it runs here and
// now, before this returns, with lists of its own all the same.
int64_t seq_fork(int64_t address) {
  struct task* task = malloc(sizeof *task);
  if (task == NULL) fail("out of memory: no thread");
  task->block = ((int64_t*)address)[0];
  task->code = ((int64_t*)address)[1];
  task->argument = address;
  pthread_mutex_lock(&lock);
  task->threaded = running < processors;
  if (task->threaded) running++;
  pthread_mutex_unlock(&lock);
  if (task->threaded) {
    // As much stack as the first thread has: calls of this nest
    pthread_attr_t attributes;
    pthread_attr_init(&attributes);
    pthread_attr_setstacksize(&attributes, (size_t)8 << 20);
    if (pthread_create(&task->thread, &attributes, run_thread, task) != 0) {
      pthread_mutex_lock(&lock);
      running--;
      pthread_mutex_unlock(&lock);
      task->threaded = 0;
    }
    pthread_attr_destroy(&attributes);
  }
  if (!task->threaded) run(task);
  live_threads++;
  return (int64_t)task;
}

// Whether the lists have blocks to take, as many as are counted at most:
// those of the two lists of blocks that were given back, and those that
// are still to erase. The first word of a block in a list is the next
// one; the last of those to erase is the memory that was never used.
enum { enough = 16 };

static int has_enough(const struct blocks* lists) {
  int n = 0;
  for (void** b = lists->heap; b != NULL && n < enough; b = *b) n++;
  for (void** b = lists->closures; b != NULL && n < enough; b = *b) n++;
  for (void** b = lists->free; *b != NULL && n < enough; b = *b) n++;
  return n >= enough;
}

// What compiled code calls first for Unsafe.join, with its lists in the
// three words at the address: waits until the function is done. The lists
// to go on with are in the three words then: other ones if those have few
// blocks, and lists that wait have enough. While this waits, another
// thread may start.
int64_t seq_join(int64_t thread) {
  struct task* task = (struct task*)thread;
  if (task->threaded) {
    pthread_mutex_lock(&lock);
    running--;
    pthread_mutex_unlock(&lock);
    pthread_join(task->thread, NULL);
    pthread_mutex_lock(&lock);
    running++;
    pthread_mutex_unlock(&lock);
  }
  if (!has_enough(&task->lists)) {
    pthread_mutex_lock(&lock);
    for (struct blocks* lists = idle; lists != NULL; lists = lists->next) {
      if (has_enough(lists)) {
        struct blocks mine = task->lists;
        task->lists = *lists;
        lists->heap = mine.heap;
        lists->free = mine.free;
        lists->closures = mine.closures;
        break;
      }
    }
    pthread_mutex_unlock(&lock);
  }
  return thread;
}

// What it calls then, with the lists in its registers again: gives the
// result of the function
int64_t seq_joined(int64_t thread) {
  struct task* task = (struct task*)thread;
  int64_t result = task->result;
  free(task);
  live_threads--;
  return result;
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
  if (live_allocations != 0)
    fprintf(stderr, "%li allocations were not released\n",
            (long)live_allocations);
  if (live_threads != 0)
    fprintf(stderr, "%li threads were not joined\n", (long)live_threads);
  return 0;
}
