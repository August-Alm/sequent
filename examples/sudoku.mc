open Stdlib

--- A sudoku solver: it tries the numbers for the first empty cell, and
--- for each one that fits, solves the rest. The program solves the
--- puzzles of a file, a line each, in parallel, and its result is the
--- number of those that have a solution.

--- A board: 9 rows of 9 cells, each a number from 1 to 9, or 0 if empty
module Board: sig
  type lin t: type
  --- The board of the 81 bytes of s, row after row: a digit is that
  --- number, any other byte is an empty cell
  val from_str(s: string): t
  val get(board: t)(row: int)(col: int): tuple(int)(t)
  val set(board: t)(row: int)(col: int)(x: int): t
  val free(board: t): unit
end = struct

  type t = int_array

  let is_digit(d: int): bool =
    0 < d + 1 && d < 10

  --- Rows and columns are counted from 0
  let is_index(i: int): bool =
    0 < i + 1 && i < 9

  let free(board: t): unit = IntArray.free(board)
  
  let get(board: t)(row: int)(col: int): tuple(int)(t) =
    if (is_index(col) && is_index(row)) then
      let x = IntArray.get(&board)(9 * row + col) in
      Tuple.mk_tuple(x)(board)
    else
      let _ = free(board) in
      Unsafe.abort(1)

  let set(board: t)(row: int)(col: int)(x: int): t =
    if (is_index(col) && is_index(row) && is_digit(x)) then
      IntArray.set(board)(9 * row + col)(x)
    else
      board

  let cells_from(board: t)(s: string)(i: int): t =
    if (i == 81) then
      let _ = Str.free(s) in
      board
    else
      let byte = Str.get(&s)(i) in
      cells_from(set(board)(i / 9)(i % 9)(byte - 48))(s)(i + 1)

  let from_str(s: string): t =
    let n = Str.length(&s) in
    if (n == 81) then
      cells_from(IntArray.make(81)(0))(s)(0)
    else
      let _ = Str.free(s) in
      Unsafe.abort(1)

end

module Sodoku: sig
  val solve(board: Board.t): option(Board.t)
  val solve_from_str(s: string): option(Board.t)
end = struct

  let check_row
      (board: Board.t)(row: int)(col: int)(num: int)
      (c: int): tuple(bool)(Board.t) =
    if(c == 9) then
      Tuple.mk_tuple(true)(board)
    else
      let v = Board.get(&board)(row)(c) in
      if(v == num) then Tuple.mk_tuple(false)(board)
      else check_row(board)(row)(col)(num)(c + 1) 

  let row_ok
      (board: Board.t)(row: int)(col: int)(num: int)
      : tuple(bool)(Board.t) =
    check_row(board)(row)(col)(num)(0)

  let check_col
      (board: Board.t)(row: int)(col: int)(num: int)
      (r: int): tuple(bool)(Board.t) =
    if(r == 9) then
      Tuple.mk_tuple(true)(board)
    else
      let v = Board.get(&board)(r)(col) in
      if(v == num) then Tuple.mk_tuple(false)(board)
      else check_col(board)(row)(col)(num)(r + 1) 

  let col_ok
      (board: Board.t)(row: int)(col: int)(num: int)
      : tuple(bool)(Board.t) =
    check_col(board)(row)(col)(num)(0)

  let check_box
      (board: Board.t)(row: int)(col: int)(num: int)
      (box_r: int)(box_c: int)(r: int)(c: int): tuple(bool)(Board.t) =
    if (r == box_r + 3) then
      Tuple.mk_tuple(true)(board)
    else if (c == box_c + 3) then
      check_box(board)(row)(col)(num)(box_r)(box_c)(r + 1)(box_c)
    else
      let v = Board.get(&board)(r)(c) in
      if(v == num) then
        Tuple.mk_tuple(false)(board)
      else
        check_box(board)(row)(col)(num)(box_r)(box_c)(r)(c + 1)

  let box_ok
      (board: Board.t)(row: int)(col: int)(num: int)
      : tuple(bool)(Board.t) =
    let box_r = (row / 3) * 3 in
    let box_c = (col / 3) * 3 in
    check_box(board)(row)(col)(num)(box_r)(box_c)(box_r)(box_c)

  --- Whether num is neither in the row, nor in the column, nor in the box
  --- of the cell.
  let is_valid
      (board: Board.t)(row: int)(col: int)(num: int)
      : tuple(bool)(Board.t) =
    let r_ok = row_ok(&board)(row)(col)(num) in
    if(r_ok) then
      let c_ok = col_ok(&board)(row)(col)(num) in
      if(c_ok) then
        box_ok(board)(row)(col)(num)
      else
        Tuple.mk_tuple(false)(board)
    else
      Tuple.mk_tuple(false)(board)

  let scan
      (board: Board.t)(r: int)(c: int)
      : tuple(option(tuple(int)(int)))(Board.t) =
    if(r == 9) then
      Tuple.mk_tuple(Option.none)(board)
    else if(c == 9) then
      scan(board)(r + 1)(0)
    else
      let v = Board.get(&board)(r)(c) in
      if(v == 0) then
        Tuple.mk_tuple(Option.some(Tuple.mk_tuple(r)(c)))(board)
      else
        scan(board)(r)(c + 1)

  --- The row and the column of the first empty cell.
  let find_empty
      (board: Board.t): tuple(option(tuple(int)(int)))(Board.t) =
    scan(board)(0)(0)

  --- Whether the board has a solution with one of n to 9 in the cell,
  --- which is empty. The board is that solution then, and else as it was.
  let try_num
      (board: Board.t)(row: int)(col: int)(n: int)
      : tuple(bool)(Board.t) =
    if(9 < n) then
      Tuple.mk_tuple(false)(board)
    else
      let valid = is_valid(&board)(row)(col)(n) in
      if(valid) then
        let board = Board.set(board)(row)(col)(n) in
        let solved = solve'(&board) in
        if(solved) then
          Tuple.mk_tuple(true)(board)
        else
          try_num(Board.set(board)(row)(col)(0))(row)(col)(n + 1)
      else
        try_num(board)(row)(col)(n + 1)

  --- Whether the board has a solution. The board is that solution then,
  --- and else as it was.
  let solve'(board: Board.t): tuple(bool)(Board.t) =
    let empty = find_empty(&board) in
    match empty with
    { Option.none => Tuple.mk_tuple(true)(board)
    ; Option.some(cell) =>
        let (row, col) = cell in
        try_num(board)(row)(col)(1)
    }

  let solve(board: Board.t): option(Board.t) =
    let solved = solve'(&board) in
    if(solved) then Option.some(board)
    else let _ = Board.free(board) in Option.none

  let solve_from_str(s: string): option(Board.t) =
    solve(Board.from_str(s))

end

--- 1 for a solution, which is freed, and 0 for none
let solved(result: option(Board.t)): int =
  match result with
  { Option.some(board) =>
      let _ = Board.free(board) in
      1
  ; Option.none => 0
  }

--- The result, which the program prints at its end, is the number of
--- puzzles of examples/inputs.txt that have a solution
let main(): int =
  match Io.lines("inputs.txt") with
  { Option.some(puzzles) =>
      let results =
        Par.run(Par.fanout_stream(Sodoku.solve_from_str)(puzzles)) in
      Stream.sum_by(solved)(results)
  ; Option.none =>
      let _ = Io.print("No puzzles in examples/inputs.txt\n") in
      0
  }
