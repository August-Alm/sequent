#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

struct ret_val_mem {
  void* mem;
  long val;
};

struct ret_val_mem asm_main0(void *heap);
struct ret_val_mem asm_main1(void *heap, int64_t input1);
struct ret_val_mem asm_main2(void *heap, int64_t input1, int64_t input2);
struct ret_val_mem asm_main3(void *heap, int64_t input1, int64_t input2, int64_t input3);
struct ret_val_mem asm_main4(void *heap, int64_t input1, int64_t input2, int64_t input3, int64_t input4);
struct ret_val_mem asm_main5(void *heap, int64_t input1, int64_t input2, int64_t input3, int64_t input4, int64_t input5);
struct ret_val_mem asm_main6(void *heap, int64_t input1, int64_t input2, int64_t input3, int64_t input4, int64_t input5, int64_t input6);
struct ret_val_mem asm_main7(void *heap, int64_t input1, int64_t input2, int64_t input3, int64_t input4, int64_t input5, int64_t input6, int64_t input7);

// What compiled code calls, by exactly these names on every platform
int64_t seq_alloc(int64_t words) __asm__("seq_alloc");
int64_t seq_free(int64_t address) __asm__("seq_free");
void seq_abort(int64_t code) __asm__("seq_abort");

// Allocations that were not given back
static long live_allocations = 0;

// The address of that many words, all 0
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
  int64_t input1 = 0, input2 = 0, input3 = 0, input4 = 0, input5 = 0, input6 = 0, input7 = 0;
  struct ret_val_mem val_mem;
  long heapsize = 1024 * 1024 * 32;
  void* heap = calloc(heapsize, sizeof(void));
  // The compiled code takes the last parameter of main first
  switch (argc) {
    case 1:
      val_mem = asm_main0(heap);
      break;
    case 2:
      input1 = (int64_t)atoi(argv[1]);
      val_mem = asm_main1(heap, input1);
      break;
    case 3:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      val_mem = asm_main2(heap, input2, input1);
      break;
    case 4:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      input3 = (int64_t)atoi(argv[3]);
      val_mem = asm_main3(heap, input3, input2, input1);
      break;
    case 5:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      input3 = (int64_t)atoi(argv[3]);
      input4 = (int64_t)atoi(argv[4]);
      val_mem = asm_main4(heap, input4, input3, input2, input1);
      break;
    case 6:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      input3 = (int64_t)atoi(argv[3]);
      input4 = (int64_t)atoi(argv[4]);
      input5 = (int64_t)atoi(argv[5]);
      val_mem = asm_main5(heap, input5, input4, input3, input2, input1);
      break;
    case 7:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      input3 = (int64_t)atoi(argv[3]);
      input4 = (int64_t)atoi(argv[4]);
      input5 = (int64_t)atoi(argv[5]);
      input6 = (int64_t)atoi(argv[6]);
      val_mem = asm_main6(heap, input6, input5, input4, input3, input2, input1);
      break;
    case 8:
      input1 = (int64_t)atoi(argv[1]);
      input2 = (int64_t)atoi(argv[2]);
      input3 = (int64_t)atoi(argv[3]);
      input4 = (int64_t)atoi(argv[4]);
      input5 = (int64_t)atoi(argv[5]);
      input6 = (int64_t)atoi(argv[6]);
      input7 = (int64_t)atoi(argv[7]);
      val_mem = asm_main7(heap, input7, input6, input5, input4, input3, input2, input1);
      break;
    default:
      printf("arguments are too many\n");
      return 1;
  }
  printf("%li\n", val_mem.val);
  free(heap);
  if (live_allocations != 0)
    fprintf(stderr, "%li allocations were not released\n", live_allocations);
  return 0;
}
