-- DSIR

-- Potential Extensions (answering your comments)
-- "What other proofs are possible?"

-- Register liveness: prove a register is dead before reuse
-- Stack alignment: prove sp is always 16-byte aligned
-- Calling convention compliance: prove callee-saved registers are preserved
-- No-alias guarantees: prove two memory operations don't overlap
-- Control flow properties: prove all paths return, no infinite loops in certain contexts

-- "Register allocations?"

-- Use dependent types to track which registers are "allocated" in scope
-- Linear types to ensure registers aren't double-assigned
-- Phantom types to track register usage through computation

-- "Other ABI invariants?"

-- Prove ra is saved/restored in non-leaf functions
-- Prove argument registers (a0-a7) are properly used
-- Prove return values go in correct registers
-- Prove frame pointer (s0) setup is correct


inductive Ty where
  | u32  : Uint32 → Ty

inductive Reg where
  -- registers Symbolic names Description Saver
  | ze                          -- Hardwired zero
  | ra                          -- Return address Caller
  | sp                          -- Stack pointer Callee
  | gp                          -- Global pointer
  | tp                          -- Thread pointer
  | t0 | t1 | t2                -- Temporary registers Caller
  | s0 | s1                     -- Saved registers Callee
  | a0 | a1                     -- Function arguments and return values Caller
  | a2 | a3 | a4 | a5 | a6 | a7 -- Function arguments Caller
  | s2 | s3 | s4 | s5 | s6 | s7 -- Saved registers Callee
  | s8 | s9 | s10 | s11         -- Saved registers Callee
  | t3 | t4 | t5 | t6           -- Temporary registers Caller
deriving Repr, BEq
open Reg

instance : ToString Reg where
  toString
  | ze => "x0"
  | ra => "ra"
  | sp => "sp"
  | gp => "gp"
  | tp => "tp"
  | t0 => "t0"
  | t1 => "t1"
  | t2 => "t2"
  | s0 => "s0"
  | s1 => "s1"
  | a0 => "a0"
  | a1 => "a1"
  | a2 => "a2"
  | a3 => "a3"
  | a4 => "a4"
  | a5 => "a5"
  | a6 => "a6"
  | a7 => "a7"
  | s2 => "s2"
  | s3 => "s3"
  | s4 => "s4"
  | s5 => "s5"
  | s6 => "s6"
  | s7 => "s7"
  | s8 => "s8"
  | s9 => "s9"
  | s10 => "s10"
  | s11 => "s11"
  | t3 => "t3"
  | t4 => "t4"
  | t5 => "t5"
  | t6 => "t6"

abbrev Imm := Int

inductive Instr where -- type level function
  | label : String → Instr
  | comment : String → Instr
  | and   : Reg → Reg → Reg → Instr
  | add   : (r1: Reg) → (r2: Reg) → Reg → Instr
  | add_g : (r1: Reg) → (r2: Reg) → Reg → (r1 = r2) → Instr
  | addi  : Reg → Reg → Imm → Instr
  | sd    : Reg → Imm → Reg → Instr
  | ld    : Reg → Imm → Reg → Instr
  | ret   : Instr

deriving Repr
  --| ite : {t : Ty} → Expr .bool → Expr t → Expr t → Expr t

def Instr.get_dirty_regs : Instr → List Reg 
  | and r _ _ => [r]
  | add r _ _ => [r]
  | add_g r _ _ _ => [r]
  | addi r _ _ => [r]
  | ld r _ _ => [r]
  | _ => []
        
structure ProgState where
  instructions : List Instr

def ProgState.dirtyRegs (ps : ProgState) : List Reg :=
  List.filter (· != sp) $ -- don't mark `sp` as a dirty register 
    List.eraseDups $ 
      List.flatten $ 
        ps.instructions.map Instr.get_dirty_regs

instance : ToString Instr where
  toString
  | .label s          => s!"{s}:"
  | .comment s        => s!"# {s}"
  | .and a b c        => s!"and    {a}, {b}, {c}"
  | .add a b c        => s!"add    {a}, {b}, {c}"
  | .add_g r1 r2 r3 _ => s!"add    {r1}, {r2}, {r3}  # with static guarentees!"
  | .addi r1 r2 imm   => s!"addi   {r1}, {r2}, {imm}"
  | .sd r1 imm r2     => s!"sd     {r1}, {imm}({r2})"
  | .ld r1 imm r2     => s!"ld     {r1}, {imm}({r2})"
  | .ret              => s!"ret"

-- Define our Monad Stack: State + IO
abbrev ProgM := StateT ProgState IO

def ProgM.dirtyRegs : ProgM (List Reg) := ProgState.dirtyRegs <$> get

-- Add a string to the state and print a message
def append_instr (xs : List Instr) : ProgM Unit := modify
  fun (ps : ProgState) => { ps with instructions := ps.instructions ++ xs }

def append_one_instr (i : Instr) : ProgM Unit := append_instr [i]

def and := fun (x y z : Reg) => append_one_instr $ Instr.and x y z
def add := fun (x y z : Reg) => append_one_instr $ Instr.add x y z
def addi := fun (x y : Reg) (i : Imm) => append_one_instr $ Instr.addi x y i
def sd := fun (r1 : Reg) (i : Imm) (r2 : Reg) => append_one_instr $ Instr.sd r1 i r2
def label := fun (s : String) => append_one_instr $ Instr.label s
def comment := fun (s : String) => append_one_instr $ Instr.comment s
def add_g := fun (x y z : Reg) (h : x = y) => append_one_instr $ Instr.add_g x y z h
def ld (x : Reg) (imm : Imm) (y : Reg) := append_one_instr $ .ld x imm y
def ret := append_one_instr .ret

syntax "//" str : term
macro_rules | `(// $s) => `(comment $s)

def Reg.push (reg : Reg) : ProgM Unit := 
    append_instr [
      .addi sp sp (-8),   -- decrement the stack pointer 8 bytes
      .sd reg 0 sp,       -- store reg.value on the stack.
    ]

def Reg.pop (reg : Reg) : ProgM Unit := append_instr [
    .ld reg 0 sp, 
    .comment s!"load stack.top into {reg}",
    .addi sp sp 8,
    .comment s!"increment the stack pointer 8 bytes",
  ]

def runProg {a : Type} (prog : ProgM a) : IO (a × ProgState) := 
  StateT.run prog $ ProgState.mk []

def with_regs (prog : ProgM Unit) : ProgM Unit := do
  let (_, ps) ← runProg prog
  let regs := ProgState.dirtyRegs ps -- get the regs 
  regs.forM push -- reserve some registers on the stack.
  prog
  regs.forM pop -- clean up regs with reserved values.

def testp1 := do
  and t0 t1 t2 // "this is an AND instruction"
  and t1 t2 t2
  and sp sp sp

def testp1' := do
  let (_, st) ← StateT.run testp1 (ProgState.mk [])
  let rs := ProgState.dirtyRegs st
  IO.println s!"With these dirty regs: {rs}"

def allo_stack_frame : ProgM Unit := do 
  addi sp sp (-16) // "allocate stack frame (keep sp 16-byte aligned)"

def save_ret_addr : ProgM Unit := do
  sd ra 8 sp // "save return address"

def save_frame_ptr : ProgM Unit := do
  sd s0 0 sp // "save frame pointer"

def set_frame_ptr : ProgM Unit := do
  addi s0 sp 16 // "set frame pointer"

def func_prologue := do
  allo_stack_frame
  save_ret_addr
  save_frame_ptr
  set_frame_ptr

def restore_ret_addr : ProgM Unit := do 
  ld ra 8 sp // "restore return address"

def restore_frame_ptr : ProgM Unit := do
  ld s0 0 sp // "restore frame pointer"

def deallocate_stack_frame : ProgM Unit := do
  addi sp sp 16 // "deallocate stack frame"

def func_epilogue := do
  restore_ret_addr
  restore_frame_ptr
  deallocate_stack_frame
  ret

def func (name : String) (p : ProgM Unit) : ProgM Unit := do
  label name
  func_prologue
  with_regs p
  func_epilogue






def myprog := do
  and t6 t6 t6
  -- guarentee that the first two registers are the same.
  add_g t2 t2 t1 (rfl)
  
  -- what other proofs are possible?
  -- register allocations?
  -- other ABI invariants?
  and ze ze ze
  addi t1 t1 0xFF 

  func "fact (n)" $ do
    -- if n < 1 then 1
    -- else n * (fact (n - 1))
    add t1 t1 t2
    add t2 t1 t2
    add t3 t1 t2
    
def test_prog (p : ProgM Unit) : IO Unit := do
  let (_, ps) ← StateT.run p (ProgState.mk [])
  IO.println ".section .text"
  IO.println ".global _start"
  IO.println "_start:"

  for i in ps.instructions do
    IO.println s!"{i}"


