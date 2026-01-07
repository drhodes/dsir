import Dsir.Asm

open Reg rv64gc

def myprog3 : ProgM Unit := do
  IO.println ".section .bss"      --  Switch to the Uninitialized Data section
  IO.println ".align 3"           --  Align to an 8-byte boundary (2^3), critical for RV64
  @: my_static_block 
  IO.println ".skip 4000"         --  Reserve `numBytes` of space
  
  func "myfunc" do
    rvar ok t0 := 1         // "test boolean value"

    
    -- Correct way to store a halfword at an indexed location
    la t2 my_static_block   -- t2 = base address of the block
    add  t2 t2 t1             -- t2 = base + offset (index)
    sh   t1 0 t2              -- Store halfword from t1 into address in t2
    
    @if ok
    @then do
      add t0 t0 t0
      add t0 t0 t0
    @else do
      add t1 t1 t1
      add t1 t1 t1

-- The main loop
def assemble (prog : ProgM a) : IO Unit := do
  let (_, prog) ← runProg prog
  IO.println ".section .text"
  IO.println ".globl _start"
  IO.println "_start:"
  IO.println ".type _start, @function"

  for i in prog.instructions do
    match i with
      | .comment _ => IO.print s!" {toString i}"
      | _          => IO.print s!"\n{toString i}"
  IO.println "\n.size _start, . - _start"

def main : IO Unit := assemble myprog3

#check String

