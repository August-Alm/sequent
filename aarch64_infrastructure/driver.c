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
  return 0;
}
