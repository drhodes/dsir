import Lean

-- DSIR: Domain Specific Intermediate Representation.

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


-- ISA Profile: RV64GC (64-bit RISC-V with General extensions:
-- Integer, Multiplication, Atomic, Floating-point, and Compressed instructions.

-- 
-- The RV64GC ISA profile includes the following components:
--     RV64I: The base 64-bit integer instruction set.
--     M (Multiply/Divide): Standard integer multiplication and division instructions.
--     A (Atomics): Standard atomic memory operations.
--     F (Single-Precision Floating-Point): Standard single-precision floating-point instructions and registers.
--     D (Double-Precision Floating-Point): Standard double-precision floating-point instructions and registers.
--     C (Compressed): Standard 16-bit compressed instructions, which improve code density and performance.
--     Zicsr: Standard control and status register (CSR) instructions.
--     Zifencei: Standard instruction-fetch fence instructions. 


-- 1. RV64I: Base Integer Instructions

-- These are the 64-bit foundations. Note the *W (Word) variants which are specific to RV64 to maintain 32-bit compatibility.
--     Arithmetic (R-Type): add, sub, sll, slt, sltu, xor, srl, sra, or, and.
--     Arithmetic 32-bit (R-Type): addw, subw, sllw, srlw, sraw.
--     Immediate (I-Type): addi, slti, sltiu, xori, ori, andi, slli, srli, srai.
--     Immediate 32-bit (I-Type): addiw, slliw, srliw, sraiw.
--     Loads (I-Type): lb, lh, lw, lbu, lhu, lwu, ld.
--     Stores (S-Type): sb, sh, sw, sd.
--     Control Flow: jal (J-Type), jalr (I-Type).
--     Branches (B-Type): beq, bne, blt, bge, bltu, bgeu.
--     Upper Immediates (U-Type): lui, auipc.

-- 2. "M" Extension: Multiplication and Division

-- Standard R-Type encoding.
--     Instructions: mul, mulh, mulhsu, mulhu, div, divu, rem, remu.
--     64-bit variants: mulw, divw, divuw, remw, remuw.

-- 3. "A" Extension: Atomic Instructions

-- Crucial for xv6 spinlocks and multi-core synchronization.
--     Load-Reserved/Store-Conditional: lr.w, sc.w, lr.d, sc.d.
--     Atomic Memory Ops (R-Type): amoadd.w/d, amoswap.w/d, amoand.w/d, amoor.w/d, amoxor.w/d, amomax.w/d, amomin.w/d.

-- 4. "F" & "D" Extensions: Single & Double Precision Floating Point

-- Requires a separate register file (FReg).
--     Loads/Stores: flw, fsw, fld, fsd.
--     Arithmetic: fadd.s/d, fsub.s/d, fmul.s/d, fdiv.s/d, fsqrt.s/d.
--     Sign Injection: fsgnj.s/d, fsgnjn.s/d, fsgnjx.s/d.
--     Comparison: feq.s/d, flt.s/d, fle.s/d.
--     Conversion: fcvt.w.s, fcvt.s.w, fcvt.d.s, etc.

-- 5. "C" Extension: Compressed Instructions

-- These are 16-bit aliases for the instructions above, used to reduce code size.
--     Examples: c.addi, c.li, c.mv, c.add, c.lw, c.sw, c.jr, c.jalr.

-- 6. Privileged & Zicsr Instructions
-- As per the riscv-privileged.pdf documentation, these are essential for the rv64gc namespace in an OS context.
--     CSR Access: csrrw (Read/Write), csrrs (Set), csrrc (Clear), csrrwi, csrrsi, csrrci.
--     Trap Management: mret, sret, uret.
--     Interrupts: wfi (Wait for Interrupt).
--     Memory Management: sfence.vma (Flush TLB).


-- setup toString instances to remove boiler plate for the following inductive types.
instance (priority := low) instToStringOfReprBare (α) [Repr α] : ToString α :=
  ⟨fun x =>
    let s := reprStr x
    match (s.splitOn ".").getLast? with
    | some t => t
    | none   => s⟩

inductive Reg where
  -- registers Symbolic names Description Saver
  | zero                          -- Hardwired zero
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
  -- floats
  | ft0 | ft1 | ft2 | ft3 | ft4 | ft5 | ft6 | ft7 -- FP Temporaries	Caller
  | fs0 | fs1 -- FP Saved Registers	Callee
  | fa0 | fa1 -- FP Arguments / Return Values	Caller
  | fa2 | fa3 | fa4 | fa5 | fa6 | fa7 -- FP Arguments	Caller
  | fs2 | fs3 | fs4 | fs5 | fs6 | fs7 | fs8 | fs9 | fs10 | fs11  -- FP Saved Registers	Callee
  | ft8 | ft9 | ft10 | ft11  -- FP Temporaries	Caller
deriving Repr, BEq
open Reg

/- --- Instruction Opcode Groupings --- -/

inductive RType where
  | add | sub | sll | slt | sltu | xor | srl | sra | or | and
deriving Repr, BEq

inductive RType32 where
  | addw | subw | sllw | srlw | sraw
deriving Repr, BEq

inductive IType where
  | addi | slti | sltiu | xori | ori | andi | slli | srli | sraggi
deriving Repr, BEq

inductive IType32 where
  | addiw | slliw | srliw | sraiw
deriving Repr, BEq

inductive LoadType where
  | lb | lh | lw | lbu | lhu | lwu | ld
deriving Repr, BEq

inductive StoreType where
  | sb | sh | sw | sd
deriving Repr, BEq

inductive BranchType where
  | beq | bne | blt | bge | bltu | bgeu
deriving Repr, BEq

inductive UType where
  | lui | auipc
deriving Repr, BEq

/-- System instructions often found in I-Type or R-Type layouts -/
inductive SystemType where
  | csrrw | csrrs | csrrc | csrrwi | csrrsi | csrrci
  | ecall | ebreak | sret | mret | wfi | sfence_vma
deriving Repr, BEq

inductive Imm where
  | i12 (val : BitVec 12)
  | b13 (val : BitVec 13)
  | j21 (val : BitVec 21)
  | u20 (val : BitVec 20)
  | lbl (name : String)
  deriving Repr, BEq

structure i12 where val : Imm deriving Repr, BEq
structure b13 where val : Imm deriving Repr, BEq
structure j21 where val : Imm deriving Repr, BEq
structure u20 where val : Imm deriving Repr, BEq

-- 1. Coercions (Int/String -> Wrapper)
instance : Coe Int i12 where coe n := ⟨.i12 (BitVec.ofInt 12 n)⟩
instance : Coe Int b13 where coe n := ⟨.b13 (BitVec.ofInt 13 n)⟩
instance : Coe Int j21 where coe n := ⟨.j21 (BitVec.ofInt 21 n)⟩
instance : Coe Int u20 where coe n := ⟨.u20 (BitVec.ofInt 20 n)⟩

instance : Coe String i12 where coe s := ⟨.lbl s⟩
instance : Coe String b13 where coe s := ⟨.lbl s⟩
instance : Coe String j21 where coe s := ⟨.lbl s⟩
instance : Coe String u20 where coe s := ⟨.lbl s⟩

-- 2. Numeric Literals (The fix for "failed to synthesize OfNat")
-- This allows writing: addi sp sp 8
instance [Coe Int T] (n : Nat) : OfNat T n where
  ofNat := ↑(n : Int)

-- 3. Negation (The fix for "failed to synthesize Neg")
-- This allows writing: addi sp sp (-16)
instance : Neg i12 where neg x := match x.val with | .i12 v => ⟨.i12 (-v)⟩ | _ => x
instance : Neg b13 where neg x := match x.val with | .b13 v => ⟨.b13 (-v)⟩ | _ => x
instance : Neg j21 where neg x := match x.val with | .j21 v => ⟨.j21 (-v)⟩ | _ => x
instance : Neg u20 where neg x := match x.val with | .u20 v => ⟨.u20 (-v)⟩ | _ => x


-- inductive Imm where
--   | i12 (val : BitVec 12)  -- For addi, li
--   | b13 (val : BitVec 13)  -- For branches
--   | j21 (val : BitVec 21)  -- For jumps
--   | u20 (val : BitVec 20)  -- For upper immediate
--   | lbl (name : String)    -- For assembly labels (unlimited width until linked)
--   deriving Repr, BEq

-- structure i12 where val : Imm deriving Repr
-- structure b13 where val : Imm deriving Repr
-- structure j21 where val : Imm deriving Repr
-- structure u20 where val : Imm deriving Repr

-- -- Coercions for Numeric Literals
-- instance : Coe Int i12 where coe n := ⟨Imm.i12 (BitVec.ofInt 12 n)⟩
-- instance : Coe Int b13 where coe n := ⟨Imm.b13 (BitVec.ofInt 13 n)⟩
-- instance : Coe Int j21 where coe n := ⟨Imm.j21 (BitVec.ofInt 21 n)⟩
-- instance : Coe Int u20 where coe n := ⟨Imm.u20 (BitVec.ofInt 20 n)⟩

-- -- Coercions for Labels (Strings)
-- instance : Coe String i12 where coe s := ⟨Imm.lbl s⟩
-- instance : Coe String b13 where coe s := ⟨Imm.lbl s⟩
-- instance : Coe String j21 where coe s := ⟨Imm.lbl s⟩
-- instance : Coe String u20 where coe s := ⟨Imm.lbl s⟩

-- -- Ensure the aliases can be printed/represented like Imm
-- -- deriving instance Repr from Imm
-- deriving instance Repr for i12
-- deriving instance Repr for b13
-- deriving instance Repr for j21
-- deriving instance Repr for u20

instance : ToString Imm where
  toString 
  | .i12 v => s!"{v.toInt}"
  | .b13 v => s!"{v.toInt}"
  | .j21 v => s!"{v.toInt}"
  | .u20 v => s!"{v.toInt}"
  | .lbl s => s

-- 2. How to print the wrapper structures
instance : ToString i12 where toString x := toString x.val
instance : ToString b13 where toString x := toString x.val
instance : ToString j21 where toString x := toString x.val
instance : ToString u20 where toString x := toString x.val

inductive Instr where
  -- R-Type: rd, rs1, rs2
  | r_type : RType → Reg → Reg → Reg → Instr
  | r_type32 : RType32 → Reg → Reg → Reg → Instr

  -- I-Type: rd, rs1, imm
  | i_type : IType → Reg → Reg → i12 → Instr
  | i_type32 : IType32 → Reg → Reg → i12 → Instr
  | load : LoadType → Reg → Reg → i12 → Instr

  -- S-Type: rs1 (base), rs2 (src), imm
  | store : StoreType → Reg → Reg → i12 → Instr

  -- B-Type: rs1, rs2, imm (offset)
  | branch : BranchType → Reg → Reg → Imm → Instr

  -- U-Type: rd, imm
  | upper : UType → Reg → u20 → Instr

  -- J-Type: rd, imm
  | jal : Reg → Imm → Instr
  | jalr : Reg → Reg → Imm → Instr

  -- System & Privileged
  | system : SystemType → Instr -- Simplified for MRET/SRET
  | csr : SystemType → Reg → Imm → Reg → Instr -- For CSRRW etc

  -- Pseudo-instructions
  | label : Imm → Instr
  | comment : String → Instr
  | li : Reg → BitVec 64 → Instr
  | ret : Instr
  | call : String → Instr  -- Takes a label name
deriving Repr, BEq

def Instr.get_dirty_regs : Instr → List Reg
  | r_type _ r _ _ => [r]
  | r_type32 _ r _ _ => [r]
  | i_type _ r _ _ => [r]
  | i_type32 _ r _ _ => [r]
  | load _ r _ _ => [r]
  | upper _ r _ => [r]
  | jal r _ => [r]
  | jalr r _ _ => [r]
  | csr _ r _ _ => [r]
  | li r _ => [r]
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
  | .label s => s!"{s}:"
  | .comment s => s!"  # {s}"
  | .r_type op rd rs1 rs2 => s!"{op} {rd}, {rs1}, {rs2}"
  | .r_type32 op rd rs1 rs2 => s!"{op} {rd}, {rs1}, {rs2}"
  | .i_type op rd rs1 imm => s!"{op} {rd}, {rs1}, {imm}"
  | .i_type32 op rd rs1 imm => s!"{op} {rd}, {rs1}, {imm}"
  | .load op rd rs1 imm => s!"{op} {rd}, {imm}({rs1})"
  -- Note: Store syntax is 'op source_reg, offset(base_reg)'
  | .store op rs1 rs2 imm => s!"{op} {rs2}, {imm}({rs1})"
  -- Note: Branch syntax is 'op rs1, rs2, label'
  | .branch op r1 r2 imm => s!"{op} {r1}, {r2}, {imm}"
  | .upper op rd imm => s!"{op} {rd}, {imm}"
  | .jal rd imm => s!"jal {rd}, {imm}"
  | .jalr rd rs1 imm => s!"jalr {rd}, {rs1}, {imm}"
  | .system type => s!"{type}"
  -- Note: CSR syntax is 'op rd, csr, rs1'
  | .csr type rd csr rs1 => s!"{type} {rd}, {csr}, {rs1}"
  | .li rd imm => s!"li {rd}, {imm.toInt}"
  | .call label => s!"call {label}"
  | .ret => "ret"

-- Define our Monad Stack: State + IO
abbrev ProgM := StateT ProgState IO

def ProgM.dirtyRegs : ProgM (List Reg) := ProgState.dirtyRegs <$> get

-- Add a string to the state and print a message
def append_instr (xs : List Instr) : ProgM Unit := modify
  fun (ps : ProgState) => { ps with instructions := ps.instructions ++ xs }

def append_one_instr (i : Instr) : ProgM Unit := append_instr [i]

namespace rv64gc
-- R-Type Instructions
def add (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .add rd rs1 rs2
def sub (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .sub rd rs1 rs2
def sll (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .sll rd rs1 rs2
def slt (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .slt rd rs1 rs2
def sltu (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .sltu rd rs1 rs2
def xor (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .xor rd rs1 rs2
def srl (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .srl rd rs1 rs2
def sra (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .sra rd rs1 rs2
def or (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .or rd rs1 rs2
def and (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type .and rd rs1 rs2

-- R-Type 32-bit Instructions
def addw (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type32 .addw rd rs1 rs2
def subw (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type32 .subw rd rs1 rs2
def sllw (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type32 .sllw rd rs1 rs2
def srlw (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type32 .srlw rd rs1 rs2
def sraw (rd rs1 rs2 : Reg) : ProgM Unit := append_one_instr $ .r_type32 .sraw rd rs1 rs2

-- I-Type Instructions
def addi (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .addi rd rs1 imm

/--
Set Less Than Immediate (Signed).

Places the value `1` in register `rd` if the value in `rs1` is less
than the sign-extended 12-bit immediate `imm` when both are treated as
signed integers. Otherwise, stores `0` in `rd`.

- `rd`: Destination register.
- `rs1`: Source register to compare.
- `imm`: 12-bit signed immediate.
-/

def slti (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .slti rd rs1 imm

def sltiu (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .sltiu rd rs1 imm
def xori (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .xori rd rs1 imm
def ori (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .ori rd rs1 imm
def andi (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .andi rd rs1 imm
def slli (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .slli rd rs1 imm
def srli (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .srli rd rs1 imm
def srai (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type .sraggi rd rs1 imm -- Note: sraggi in definition

-- I-Type 32-bit Instructions
def addiw (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type32 .addiw rd rs1 imm
def slliw (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type32 .slliw rd rs1 imm
def srliw (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type32 .srliw rd rs1 imm
def sraiw (rd rs1 : Reg) (imm : i12) : ProgM Unit := append_one_instr $ .i_type32 .sraiw rd rs1 imm

-- Load Instructions (I-Type)
def lb (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lb rd rs1 imm
def lh (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lh rd rs1 imm
def lw (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lw rd rs1 imm
def lbu (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lbu rd rs1 imm
def lhu (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lhu rd rs1 imm
def lwu (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .lwu rd rs1 imm
def ld (rd : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .load .ld rd rs1 imm

-- Store Instructions (S-Type)
def sb (rs2 : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .store .sb rs1 rs2 imm
def sh (rs2 : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .store .sh rs1 rs2 imm
def sw (rs2 : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .store .sw rs1 rs2 imm
def sd (rs2 : Reg) (imm : i12) (rs1 : Reg) : ProgM Unit := append_one_instr $ .store .sd rs1 rs2 imm

-- Branch Instructions (B-Type)
def beq (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .beq rs1 rs2 imm
def bne (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .bne rs1 rs2 imm

/--
Branch if Less Than (Signed).

Compares the values in `rs1` and `rs2` as signed 64-bit integers.  If
`rs1` is less than `rs2`, the program jumps to the target address
specified by the 13-bit immediate `imm`.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: 13-bit signed offset or label.
-/
def blt (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .blt rs1 rs2 imm
def bge (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .bge rs1 rs2 imm
def bltu (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .bltu rs1 rs2 imm
def bgeu (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .branch .bgeu rs1 rs2 imm

-- Upper Immediate Instructions (U-Type)
def lui (rd : Reg) (imm : u20) : ProgM Unit := append_one_instr $ .upper .lui rd imm
def auipc (rd : Reg) (imm : u20) : ProgM Unit := append_one_instr $ .upper .auipc rd imm

-- Jump Instructions
def jal (rd : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .jal rd imm
def jalr (rd : Reg) (rs1 : Reg) (imm : Imm) : ProgM Unit := append_one_instr $ .jalr rd rs1 imm

-- System Instructions
def csrrw (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrw rd csr_imm rs1
def csrrs (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrs rd csr_imm rs1
def csrrc (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrc rd csr_imm rs1
def csrrwi (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrwi rd csr_imm rs1
def csrrsi (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrsi rd csr_imm rs1
def csrrci (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := append_one_instr $ .csr .csrrci rd csr_imm rs1

def ecall : ProgM Unit := append_one_instr $ .system .ecall
def ebreak : ProgM Unit := append_one_instr $ .system .ebreak
def sret : ProgM Unit := append_one_instr $ .system .sret
def mret : ProgM Unit := append_one_instr $ .system .mret
def wfi : ProgM Unit := append_one_instr $ .system .wfi
def sfence_vma : ProgM Unit := append_one_instr $ .system .sfence_vma

-- Pseudo-instructions
def label (imm : Imm) : ProgM Unit := append_one_instr $ .label imm
--def label_type (s : String) : ProgM Unit := append_one_instr $ .label s
def comment (s : String) : ProgM Unit := append_one_instr $ .comment s
def li (rd : Reg) (imm : BitVec 64) : ProgM Unit := append_one_instr $ .li rd imm
def ret : ProgM Unit := append_one_instr .ret
def call (s : String) : ProgM Unit := append_one_instr $ .call s

end rv64gc

open rv64gc

syntax "//" str : term
macro_rules | `(// $s) => `(rv64gc.comment $s)

def Reg.push (reg : Reg) : ProgM Unit := do
  addi sp sp (-8)   -- decrement the stack pointer 8 bytes
  sd reg 0 sp       -- store reg.value on the stack.

def Reg.pop (reg : Reg) : ProgM Unit := do
  ld reg 0 sp
  comment s!"load stack.top into {reg}"
  addi sp sp 8
  comment s!"increment the stack pointer 8 bytes"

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
  --.type _start, @function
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
  label (Imm.lbl name)
  func_prologue
  with_regs p
  func_epilogue

open Lean Elab Term Meta

syntax "rvar " ident ident " := " term : doElem

macro_rules
  | `(doElem| rvar $varName $regName := $num:num) => 
    `(doElem| do 
      let $varName : Reg := $regName; 
      rv64gc.li $regName (BitVec.ofInt 64 (Int.ofNat $num)))
      
  | `(doElem| rvar $varName $regName := $val:ident) => 
    `(doElem| do 
      let $varName : Reg := $regName; 
      rv64gc.addi $regName $val 0)
      
  | `(doElem| rvar $varName $regName := $val:term) => 
    `(doElem| do 
      let $varName : Reg := $regName; 
      rv64gc.li $regName (BitVec.ofInt 64 (Int.ofNat $val)))

def inc (r : Reg) : ProgM Unit := addi r r 1
def dec (r : Reg) : ProgM Unit := addi r r (-1)

open Lean



syntax "@goto " ident : doElem
macro_rules
  | `(doElem| @goto $label_name) => do  
      let name_str := label_name.getId.toString
      `(doElem| rv64gc.jal zero (.lbl $(quote name_str)))

syntax "@call " ident : doElem
macro_rules
  | `(doElem| @call $label_name) => do  
      let name_str := label_name.getId.toString
      `(doElem| rv64gc.call $(quote name_str))

/-- Converts a Lean internal Name into an assembly-safe string (e.g., L_if_else_5) -/
def toLabelStr (pre : String) (n : Lean.Name) : String :=  s!"L_{pre}_{n.hash}"

syntax "@if " ident "@then " doElem "@else " doElem : doElem

macro_rules
  | `(doElem| @if $cond_reg @then $then_block @else $else_block) => do
    let else_id ← Lean.Macro.addMacroScope `else_label
    let end_id  ← Lean.Macro.addMacroScope `else_label
    
    let else_label : String := toLabelStr "else" else_id
    let end_label : String := toLabelStr "end" end_id

    `(doElem| do
        -- 1. If cond == 0, jump to else branch
        rv64gc.beq $cond_reg zero (Imm.lbl $(quote else_label))
        -- 2. Execute the Then block
        $then_block:doElem  
        
        -- 3. Unconditional jump to end
        -- Lean uses (Coe String j21) to wrap this label automatically
        rv64gc.jal zero (Imm.lbl $(quote end_label))

        -- 4. The Else branch
        rv64gc.label (Imm.lbl $(quote else_label))
        $else_block:doElem

        -- 5. The End label
        rv64gc.label (Imm.lbl $(quote end_label))
    )

syntax "@:" ident : doElem
macro_rules
  | `(doElem| @: $label_name ) => do  
      let name_str : String := label_name.getId.toString
      `(doElem| do
         let $label_name : Imm := Imm.lbl $(quote name_str)
         label (Imm.lbl $(quote name_str)))

def repeatM (n : Nat) (p : ProgM Unit) : ProgM Unit := do
    match n with
    | 0 => p
    | Nat.succ m => p; repeatM m p           

def myprog2 := func "fact" $ do
  add t0 t0 t0
  @call fact 

def myprog := func "myprog" $ do
  rvar ok t0 := 1         // "test boolean value"
  
  @: the_beginning --------------------------------------------

  blt t0 t0 the_beginning
  add t0 t0 t0
  
  @goto the_beginning

  @if ok
  @then do
    add t0 t0 t0
    add t0 t0 t0
  @else do
    add t1 t1 t1
    add t1 t1 t1

-- Preserved invariant principle.  
def nop : ProgM Unit := return 

def state_machine1 := do
  rvar state t0 := 0
  rvar counter t1 := 0
 
  slti t3 counter 3 // "t3 := counter < 3"
  @if t3 -- boolean 1 or 0
  @then @goto state_one
  @else nop

  
  

--     // if (counter < 3) goto state_one
--     if (counter < 3) goto state_one; // RV64: blt x11, x12, state_one 

--     // else goto state_two
--     goto state_two;                 // RV64: j state_two

-- state_two: // Label 
--     // if (counter >= 5) goto state_end
--     if (counter >= 5) goto state_end; // RV64: bge x11, x13, state_end

--     // else goto state_one
--     goto state_one;                 // RV64: j state_one

-- state_end: // Label
--     return 0;                       // RV64: ret
-- }


-- def test_prog (p : ProgM Unit) : IO Unit := do
--   let (_, ps) ← StateT.run p (ProgState.mk [])
--   IO.println ".section .text"
--   IO.println ".global _start"
--   IO.println "_start:"

--   for i in ps.instructions do
--     IO.println s!"{i}"
