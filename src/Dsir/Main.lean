import Dsir.Types
import Dsir.Asm

open Reg rv64gc

def clear (r : Reg) := xor r r r


def myprog3 : ProgM Unit := do
  -- allocate a 4000 byte static block of memory.
  section_bss
  align 3
  @: my_static_block 
  skip 4000

  -- TODO create a section 
  raw ".section .text"
  raw ".globl _start"
  raw "_start:"
  raw ".type _start, @function"

  func "myfunc" do
    rvar ok t0 := 5         // "test boolean value"

      
    
    -- li t3 0x7ff // "load immediate value into t3"
    -- la t2 my_static_block   -- t2 = base address of the block    
    -- sd t3 0 t2              -- Store word from t3 into address in t2
    -- @:done
    
    -- @if ok
    -- @then do
    --   add t0 t0 t0
    --   add t0 t0 t0
    -- @else do
    --   add t1 t1 t1
    --   add t1 t1 t1
  
    -- add t1 t1 t1

-- The main loop
def assemble (prog : ProgM a) : IO Unit := do
  let (_, prog) ← runProg prog
 
  for i in prog.instructions do
    match i with
      | .comment _ => IO.print s!" {toString i}"
      | _          => IO.print s!"\n{toString i}"
  IO.println "\n.size _start, . - _start"

def main : IO Unit := assemble myprog3

#check String

