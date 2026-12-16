#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

struct ret_val_mem {
  void* mem;
  long val;
};

// The main of the program: it takes no parameters
struct ret_val_mem asm_main0(void *heap);

// Allocations that were not given back
static long live_allocations = 0;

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
  struct ret_val_mem val_mem = asm_main0(heap);
  printf("%li\n", val_mem.val);
  free(heap);
  if (live_allocations != 0)
    fprintf(stderr, "%li allocations were not released\n", live_allocations);
  return 0;
}
