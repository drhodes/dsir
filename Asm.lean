import Lean

-- DSIR: Domain Specific Intermediate Representation.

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
deriving Repr, BEq
open Reg

inductive FReg where
  | ft0 | ft1 | ft2 | ft3 | ft4 | ft5 | ft6 | ft7 -- FP Temporaries	Caller
  | fs0 | fs1 -- FP Saved Registers	Callee
  | fa0 | fa1 -- FP Arguments / Return Values	Caller
  | fa2 | fa3 | fa4 | fa5 | fa6 | fa7 -- FP Arguments	Caller
  | fs2 | fs3 | fs4 | fs5 | fs6 | fs7 | fs8 | fs9 | fs10 | fs11  -- FP Saved Registers	Callee
  | ft8 | ft9 | ft10 | ft11  -- FP Temporaries	Caller
deriving Repr, BEq
open FReg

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


/- --- Floating-Point Instruction Opcode Groupings --- -/

/-- Standard Floating-Point R-Type: Arithmetic and Square Root -/
inductive FRType where
  | fadd_s | fsub_s | fmul_s | fdiv_s | fsqrt_s -- Single Precision
  | fadd_d | fsub_d | fmul_d | fdiv_d | fsqrt_d -- Double Precision
  | fmin_s | fmax_s | fmin_d | fmax_d           -- Min/Max
deriving Repr, BEq

/-- R4-Type: Fused Multiply-Add instructions (rd = (rs1 * rs2) + rs3) -/
inductive R4Type where
  | fmadd_s | fmsub_s | fnmsub_s | fnmadd_s -- Single Precision
  | fmadd_d | fmsub_d | fnmsub_d | fnmadd_d -- Double Precision
deriving Repr, BEq

/-- Sign-Injection: Used for fsgnj (copy), fsgnjn (negate), fsgnjx (xor) -/
inductive FSgnType where
  | fsgnj_s | fsgnjn_s | fsgnjx_s -- Single Precision
  | fsgnj_d | fsgnjn_d | fsgnjx_d -- Double Precision
deriving Repr, BEq

/-- Conversion and Move: Between Float/Integer registers and Single/Double formats -/
inductive FConvType where
  | fcvt_w_s  | fcvt_wu_s | fcvt_s_w  | fcvt_s_wu -- 32-bit Int <-> SP Float
  | fcvt_l_s  | fcvt_lu_s | fcvt_s_l  | fcvt_s_lu -- 64-bit Int <-> SP Float
  | fcvt_w_d  | fcvt_wu_d | fcvt_d_w  | fcvt_d_wu -- 32-bit Int <-> DP Float
  | fcvt_l_d  | fcvt_lu_d | fcvt_d_l  | fcvt_d_lu -- 64-bit Int <-> DP Float
  | fcvt_s_d  | fcvt_d_s                          -- SP Float <-> DP Float
  | fmv_x_w   | fmv_w_x   | fmv_x_d   | fmv_d_x   -- Direct Bit Moves (X <-> F)
  | fclass_s  | fclass_d                          -- Data Classification
deriving Repr, BEq

/-- Floating-Point Comparisons: Results are stored in Integer Registers -/
inductive FCompType where
  | feq_s | flt_s | fle_s -- Single Precision
  | feq_d | flt_d | fle_d -- Double Precision
deriving Repr, BEq

/-- Floating-Point Loads: Memory to F-Register -/
inductive FLoadType where
  | flw | fld
deriving Repr, BEq

/-- Floating-Point Stores: F-Register to Memory -/
inductive FStoreType where
  | fsw | fsd
deriving Repr, BEq

--


inductive Imm where
  | num : Int → Imm
  | lbl (name : String)
deriving Repr, BEq

instance : ToString Imm where
  toString
    | .num n => toString n
    | .lbl s => s

instance : Coe Nat Imm where
  coe i := Imm.num i

instance : Coe Int Imm where
  coe i := Imm.num i

instance (n : Nat) : OfNat Imm n where
  ofNat := Imm.num (Int.ofNat n)

instance : Neg Imm where
  neg x := match x with
    | .num n => .num (- n)
    | .lbl s => .lbl s -- todo, this introduces a bug 


inductive Instr where
  -- R-Type: rd, rs1, rs2
  | r_type : RType → Reg → Reg → Reg → Instr
  | r_type32 : RType32 → Reg → Reg → Reg → Instr

  -- I-Type: rd, rs1, imm
  | i_type : IType → Reg → Reg → Imm → Instr
  | i_type32 : IType32 → Reg → Reg → Imm → Instr
  | load : LoadType → Reg → Reg → Imm → Instr

  -- S-Type: rs1 (base), rs2 (src), imm
  | store : StoreType → Reg → Reg → Imm → Instr

  -- B-Type: rs1, rs2, imm (offset)
  | branch : BranchType → Reg → Reg → Imm → Instr

  -- U-Type: rd, imm
  | upper : UType → Reg → Imm → Instr

  -- J-Type: rd, imm
  | jal : Reg → Imm → Instr
  | jalr : Reg → Reg → Imm → Instr

  -- Floating-Point R-Type: rd (FReg), rs1 (FReg), rs2 (FReg)
  | f_compute : FRType → FReg → FReg → FReg → Instr

  -- Floating-Point R4-Type: rd (FReg), rs1 (FReg), rs2 (FReg), rs3 (FReg)
  -- Used for fmadd, fmsub, etc.
  | f_r4type : R4Type → FReg → FReg → FReg → FReg → Instr

  -- Floating-Point Sign-Injection: rd (FReg), rs1 (FReg), rs2 (FReg)
  | f_sgn : FSgnType → FReg → FReg → FReg → Instr

  -- Floating-Point Conversion/Move:
  -- Note: These often mix Reg (Integer) and FReg (Float)
  | f_conv : FConvType → Reg → FReg → Instr  -- e.g., fcvt.w.s (Float to Int)
  | f_from_int : FConvType → FReg → Reg → Instr -- e.g., fcvt.s.w (Int to Float)
  | f_move_x_f : FConvType → Reg → FReg → Instr -- e.g., fmv.x.w (Move bits to Int)
  | f_move_f_x : FConvType → FReg → Reg → Instr -- e.g., fmv.w.x (Move bits to Float)

  -- Floating-Point Compare: rd (Integer Reg), rs1 (FReg), rs2 (FReg)
  | f_comp : FCompType → Reg → FReg → FReg → Instr

  -- Floating-Point Load: rd (FReg), rs1 (Base Reg), imm
  | f_load : FLoadType → FReg → Reg → Imm → Instr

  -- Floating-Point Store: rs1 (Base Reg), rs2 (Src FReg), imm
  | f_store : FStoreType → Reg → FReg → Imm → Instr

  -- System & Privileged
  | system : SystemType → Instr -- Simplified for MRET/SRET
  | csr : SystemType → Reg → Imm → Reg → Instr -- For CSRRW etc

  -- Pseudo-instructions
  | label : Imm → Instr
  | comment : String → Instr
  | li : Reg → BitVec 64 → Instr
  | ret : Instr
  | call : Imm → Instr  -- Takes a label name
  | la : Reg → Imm → Instr   -- Load address of a label into a registe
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

  --- Floating Point ToString ---
  | .f_compute op rd rs1 rs2 => s!"{op} {rd}, {rs1}, {rs2}"
  | .f_r4type op rd rs1 rs2 rs3 => s!"{op} {rd}, {rs1}, {rs2}, {rs3}"
  | .f_sgn op rd rs1 rs2 => s!"{op} {rd}, {rs1}, {rs2}"
  
  -- Conversion/Move
  | .f_conv op rd rs1 => s!"{op} {rd}, {rs1}"         -- Float to Int
  | .f_from_int op rd rs1 => s!"{op} {rd}, {rs1}"     -- Int to Float
  | .f_move_x_f op rd rs1 => s!"{op} {rd}, {rs1}"     -- Bitcopy F -> X
  | .f_move_f_x op rd rs1 => s!"{op} {rd}, {rs1}"     -- Bitcopy X -> F  
  | .f_comp op rd rs1 rs2 => s!"{op} {rd}, {rs1}, {rs2}"
  
  -- FP Load/Store (Standard offset(base) syntax)
  | .f_load op rd rs1 imm => s!"{op} {rd}, {imm}({rs1})"
  | .f_store op rs1 rs2 imm => s!"{op} {rs2}, {imm}({rs1})" 

  | .system type => s!"{type}"
  -- Note: CSR syntax is 'op rd, csr, rs1'
  | .csr type rd csr rs1 => s!"{type} {rd}, {csr}, {rs1}"
  | .li rd imm => s!"li {rd}, {imm}"
  | .la rd imm => s!"la {rd}, {imm}"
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

/--
Add.
Adds the 64-bit values in `rs1` and `rs2` and stores the result in `rd`.
-/

def add (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .add rd rs1 rs2

/--
Subtract.
Subtracts the 64-bit value in `rs2` from `rs1` and stores the result in `rd`.
-/
def sub (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .sub rd rs1 rs2

/--
Shift Left Logical.
Shifts the value in `rs1` left by the amount in the lower 6 bits of `rs2`.
-/
def sll (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .sll rd rs1 rs2

/--
Set Less Than (Signed).
Sets `rd` to 1 if `rs1 < rs2` signed; otherwise 0.
-/
def slt (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .slt rd rs1 rs2

/--
Set Less Than (Unsigned).
Sets `rd` to 1 if `rs1 < rs2` unsigned; otherwise 0.
-/
def sltu (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .sltu rd rs1 rs2

/--
Bitwise XOR.
Performs a bitwise XOR on `rs1` and `rs2` and stores the result in `rd`.
-/
def xor (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .xor rd rs1 rs2

/--
Shift Right Logical.
Shifts `rs1` right by `rs2` (lower 6 bits), filling vacated bits with 0.
-/
def srl (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .srl rd rs1 rs2

/--
Shift Right Arithmetic.
Shifts `rs1` right by `rs2` (lower 6 bits), sign-extending the result.
-/
def sra (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .sra rd rs1 rs2

/--
Bitwise OR.
Performs a bitwise OR on `rs1` and `rs2` and stores the result in `rd`.
-/
def or (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .or rd rs1 rs2

/--
Bitwise AND.
Performs a bitwise AND on `rs1` and `rs2` and stores the result in `rd`.
-/
def and (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type .and rd rs1 rs2

-- R-Type 32-bit Instructions

/--
Add Word.
Adds the lower 32 bits of `rs1` and `rs2`, sign-extending the 32-bit result to 64 bits.
-/
def addw (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type32 .addw rd rs1 rs2

/--
Subtract Word.
Subtracts the lower 32 bits of `rs2` from `rs1`, sign-extending the 32-bit result to 64 bits.
-/
def subw (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type32 .subw rd rs1 rs2

/--
Shift Left Logical Word.
Shifts lower 32 bits of `rs1` left by `rs2` (5 bits), sign-extending the result to 64 bits.
-/
def sllw (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type32 .sllw rd rs1 rs2

/--
Shift Right Logical Word.
Shifts lower 32 bits of `rs1` right logically by `rs2` (5 bits), sign-extending the result to 64 bits.
-/
def srlw (rd rs1 rs2 : Reg) : ProgM Unit :=
  append_one_instr $ .r_type32 .srlw rd rs1 rs2

/--
Shift Right Arithmetic Word.
Shifts lower 32 bits of `rs1` right arithmetically by `rs2` (5 bits), sign-extending the result to 64 bits.
-/
def sraw (rd rs1 rs2 : Reg) : ProgM Unit := 
  append_one_instr $ .r_type32 .sraw rd rs1 rs2

/--
Add Immediate.
Adds sign-extended 12-bit `imm` to `rs1` and stores the result in `rd`.
-/
def addi (rd rs1 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .i_type .addi rd rs1 imm

/--
Set Less Than Immediate (Signed).
 
Places the value `1` in register `rd` if the value in `rs1` is less
than the sign-extended 12-bit immediate `imm` when both are treated as
signed integers. Otherwise, stores `0` in `rd`.
 
 `rd`: Destination register.
 `rs1`: Source register to compare.
 `imm`: 12-bit signed immediate.
-/ 

def slti (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .slti rd rs1 imm
 

/--
Set Less Than Immediate (Unsigned).
Sets `rd` to 1 if `rs1` is less than sign-extended `imm` (treated as unsigned); otherwise 0.
-/
def sltiu (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .sltiu rd rs1 imm

/--
Bitwise XOR Immediate.
XORs `rs1` with sign-extended 12-bit `imm`.
-/
def xori (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .xori rd rs1 imm

/--
Bitwise OR Immediate.
ORs `rs1` with sign-extended 12-bit `imm`.
-/
def ori (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .ori rd rs1 imm

/--
Bitwise AND Immediate.
ANDs `rs1` with sign-extended 12-bit `imm`.
-/
def andi (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .andi rd rs1 imm

/--
Shift Left Logical Immediate.
Shifts `rs1` left by the immediate value (6 bits for RV64).
-/
def slli (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .slli rd rs1 imm

/--
Shift Right Logical Immediate.
Shifts `rs1` right logically by the immediate value.
-/
def srli (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .srli rd rs1 imm

/--
Shift Right Arithmetic Immediate.
Shifts `rs1` right arithmetically by the immediate value.
-/
def srai (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type .sraggi rd rs1 imm


-- I-Type 32-bit Instructions

/--
Add Immediate Word.

Adds the sign-extended 12-bit immediate `imm` to the value in `rs1`, 
truncates the result to 32 bits, and then sign-extends those 32 bits 
to 64 bits before storing the result in `rd`.

- `rd`: Destination register (receives sign-extended 32-bit result).
- `rs1`: Source register.
- `imm`: 12-bit signed immediate.
-/
def addiw (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type32 .addiw rd rs1 imm

/--
Shift Left Logical Immediate Word.

Shifts the lower 32 bits of `rs1` left by the 5-bit shift amount 
encoded in the immediate. The resulting 32-bit value is sign-extended 
to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `rs1`: Source register.
- `imm`: 5-bit shift amount (stored in the lower bits of the Imm).
-/
def slliw (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type32 .slliw rd rs1 imm

/--
Shift Right Logical Immediate Word.

Extracts the lower 32 bits of `rs1` and shifts them right logically 
by the 5-bit shift amount (filling with zeros). The resulting 32-bit 
value is sign-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `rs1`: Source register.
- `imm`: 5-bit shift amount.
-/
def srliw (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type32 .srliw rd rs1 imm

/--
Shift Right Arithmetic Immediate Word.

Extracts the lower 32 bits of `rs1` and shifts them right arithmetically 
by the 5-bit shift amount (preserving the sign of the 31st bit). The 
resulting 32-bit value is sign-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `rs1`: Source register.
- `imm`: 5-bit shift amount.
-/
def sraiw (rd rs1 : Reg) (imm : Imm) : ProgM Unit :=
  append_one_instr $ .i_type32 .sraiw rd rs1 imm


-- Load Instructions (I-Type)

/--
Load Byte (Signed).

Loads an 8-bit value from the memory address formed by adding the 
sign-extended 12-bit immediate `imm` to the value in `rs1`. The 
8-bit value is then sign-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lb (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lb rd rs1 imm

/--
Load Halfword (Signed).

Loads a 16-bit value from the memory address formed by adding `imm` 
to `rs1`. The 16-bit value is sign-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lh (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lh rd rs1 imm

/--
Load Word (Signed).

Loads a 32-bit value from the memory address formed by adding `imm` 
to `rs1`. The 32-bit value is sign-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lw (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lw rd rs1 imm

/--
Load Byte (Unsigned).

Loads an 8-bit value from the memory address formed by adding `imm` 
to `rs1`. The 8-bit value is zero-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lbu (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lbu rd rs1 imm

/--
Load Halfword (Unsigned).

Loads a 16-bit value from the memory address formed by adding `imm` 
to `rs1`. The 16-bit value is zero-extended to 64 bits and stored in `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lhu (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lhu rd rs1 imm

/--
Load Word (Unsigned).

Loads a 32-bit value from the memory address formed by adding `imm` 
to `rs1`. The 32-bit value is zero-extended to 64 bits and stored in `rd`.
This is specific to RV64, as RV32 words fill the whole register.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def lwu (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .lwu rd rs1 imm

/--
Load Doubleword.

Loads a full 64-bit value from the memory address formed by adding 
the sign-extended 12-bit immediate `imm` to the value in `rs1`. The 
value is stored directly into `rd`.

- `rd`: Destination register.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def ld (rd : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .load .ld rd rs1 imm

-- Store Instructions (S-Type)

/--
Store Byte.

Stores the least-significant 8 bits of register `rs2` into the memory 
address formed by adding the sign-extended 12-bit immediate `imm` 
to the base address in `rs1`.

- `rs2`: Source register containing the data to be stored.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def sb (rs2 : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .store .sb rs1 rs2 imm

/--
Store Halfword.

Stores the least-significant 16 bits of register `rs2` into the memory 
address formed by adding the sign-extended 12-bit immediate `imm` 
to the base address in `rs1`.

- `rs2`: Source register containing the data to be stored.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def sh (rs2 : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .store .sh rs1 rs2 imm

/--
Store Word.

Stores the least-significant 32 bits of register `rs2` into the memory 
address formed by adding the sign-extended 12-bit immediate `imm` 
to the base address in `rs1`.

- `rs2`: Source register containing the data to be stored.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def sw (rs2 : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit :=
  append_one_instr $ .store .sw rs1 rs2 imm

/--
Store Doubleword.

Stores the full 64-bit value of register `rs2` into the memory 
address formed by adding the sign-extended 12-bit immediate `imm` 
to the base address in `rs1`.

- `rs2`: Source register containing the data to be stored.
- `imm`: 12-bit signed offset.
- `rs1`: Base address register.
-/
def sd (rs2 : Reg) (imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .store .sd rs1 rs2 imm

-----------------------------------------------------------------------------
-- BRANCH INSTRUCTIONS (B-Type)

/--
Branch if Equal.

Compares the values in `rs1` and `rs2`. If they are equal, the program 
jumps to the target address calculated by adding the sign-extended 
immediate `imm` to the current PC.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset (representing a 13-bit PC-relative destination).
-/
def beq (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .beq rs1 rs2 imm

/--
Branch if Not Equal.

Compares the values in `rs1` and `rs2`. If they are not equal, the 
program jumps to the target address.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset.
-/
def bne (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .bne rs1 rs2 imm

/--
Branch if Less Than (Signed).

Compares the values in `rs1` and `rs2` as signed integers. If `rs1` is 
less than `rs2`, the program jumps to the target address.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset.
-/
def blt (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .blt rs1 rs2 imm

/--
Branch if Greater than or Equal (Signed).

Compares the values in `rs1` and `rs2` as signed integers. If `rs1` is 
greater than or equal to `rs2`, the program jumps to the target address.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset.
-/
def bge (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .bge rs1 rs2 imm

/--
Branch if Less Than (Unsigned).

Compares the values in `rs1` and `rs2` as unsigned integers. If `rs1` 
is less than `rs2`, the program jumps to the target address.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset.
-/
def bltu (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .bltu rs1 rs2 imm

/--
Branch if Greater than or Equal (Unsigned).

Compares the values in `rs1` and `rs2` as unsigned integers. If `rs1` 
is greater than or equal to `rs2`, the program jumps to the target address.

- `rs1`: First source register.
- `rs2`: Second source register.
- `imm`: Signed offset.
-/
def bgeu (rs1 rs2 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .branch .bgeu rs1 rs2 imm


-----------------------------------------------------------------------------
-- UPPER IMMEDIATE INSTRUCTIONS (U-Type)

/--
Load Upper Immediate.

Builds a 32-bit value by placing the 20-bit unsigned immediate `imm` 
into the upper 20 bits (bits 31–12) and filling the lower 12 bits with zeros. 
In RV64, this 32-bit result is then sign-extended to 64 bits and 
stored in `rd`.

- `rd`: Destination register.
- `imm`: 20-bit unsigned immediate.
-/
def lui (rd : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .upper .lui rd imm

/--
Add Upper Immediate to PC.

Forms a 32-bit offset by placing the 20-bit unsigned immediate `imm` 
into the upper 20 bits and filling the lower 12 bits with zeros. 
This offset is sign-extended to 64 bits and added to the address 
of the `auipc` instruction itself (the current PC). The result 
is stored in `rd`.

- `rd`: Destination register.
- `imm`: 20-bit unsigned immediate.
-/
def auipc (rd : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .upper .auipc rd imm

-----------------------------------------------------------------------------
-- JUMP INSTRUCTIONS

/--
Jump and Link.

Performs an unconditional jump to a PC-relative address. The offset is 
formed by sign-extending the 20-bit immediate (which represents a 
multiple of 2 bytes) and adding it to the current PC. The address of 
the instruction following the jump (PC + 4) is stored in register `rd`.

- `rd`: Destination register (the link register, often `x1/ra`).
- `imm`: 21-bit signed PC-relative offset.
-/
def jal (rd : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .jal rd imm

/--
Jump and Link Register.

Performs an unconditional jump to an absolute address formed by adding 
the sign-extended 12-bit immediate `imm` to the value in register `rs1`, 
then setting the least-significant bit of the result to zero. The 
address of the instruction following the jump (PC + 4) is stored in `rd`.

- `rd`: Destination register (to save the return address).
- `rs1`: Source register containing the base address.
- `imm`: 12-bit signed offset.
-/
def jalr (rd : Reg) (rs1 : Reg) (imm : Imm) : ProgM Unit := 
  append_one_instr $ .jalr rd rs1 imm


-----------------------------------------------------------------------------
-- SYSTEM INSTRUCTIONS

/--
CSR Read and Write.

Atomically reads the current value of the CSR addressed by `csr_imm` and 
stores it in `rd`. It then overwrites the CSR with the full 64-bit 
value from register `rs1`.

- `rd`: Destination register to hold the old CSR value.
- `csr_imm`: 12-bit CSR address.
- `rs1`: Source register containing the new value.
-/
def csrrw (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrw rd csr_imm rs1

/--
CSR Read and Set Bits.

Atomically reads the CSR value and stores it in `rd`. It then updates 
the CSR by performing a bitwise OR with the value in `rs1`. Any bit 
high in `rs1` will be set in the CSR; bits that are zero in `rs1` 
remain unchanged in the CSR.

- `rd`: Destination register to hold the old CSR value.
- `csr_imm`: 12-bit CSR address.
- `rs1`: Bitmask of bits to be set.
-/
def csrrs (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrs rd csr_imm rs1

/--
CSR Read and Clear Bits.

Atomically reads the CSR value and stores it in `rd`. It then updates 
the CSR by performing a bitwise AND with the bitwise NOT of `rs1`. 
Any bit high in `rs1` will be cleared in the CSR.

- `rd`: Destination register to hold the old CSR value.
- `csr_imm`: 12-bit CSR address.
- `rs1`: Bitmask of bits to be cleared.
-/
def csrrc (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrc rd csr_imm rs1

/--
CSR Read and Write Immediate.

Similar to `csrrw`, but instead of using a register, it uses a 
zero-extended 5-bit immediate (found in the `rs1` field of the 
instruction) to overwrite the CSR.

- `rd`: Destination register for the old CSR value.
- `csr_imm`: 12-bit CSR address.
- `rs1`: 5-bit unsigned immediate (zero-extended).
-/
def csrrwi (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrwi rd csr_imm rs1

/--
CSR Read and Set Bits Immediate.

Atomically reads the CSR and updates it by bitwise ORing it with 
a 5-bit zero-extended immediate. This is frequently used to set 
specific low-indexed status bits.

- `rd`: Destination register.
- `csr_imm`: 12-bit CSR address.
- `rs1`: 5-bit bitmask (immediate).
-/
def csrrsi (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrsi rd csr_imm rs1

/--
CSR Read and Clear Bits Immediate.

Atomically reads the CSR and clears the bits specified by the 5-bit 
zero-extended immediate.

- `rd`: Destination register.
- `csr_imm`: 12-bit CSR address.
- `rs1`: 5-bit bitmask (immediate).
-/
def csrrci (rd : Reg) (csr_imm : Imm) (rs1 : Reg) : ProgM Unit := 
  append_one_instr $ .csr .csrrci rd csr_imm rs1

/--
Environment Call.

Requests a service from the execution environment by raising an 
environment-call exception. This effectively transfers control from 
a less-privileged mode to a more-privileged mode (e.g., User to 
Supervisor for a system call).

- Action: Sets the appropriate `cause` register and jumps to the 
  trap-handler address defined in `mtvec` or `stvec`.
-/
def ecall : ProgM Unit :=
  append_one_instr $ .system .ecall

/--
Environment Breakpoint.

Used by debuggers to cause control to be transferred to a debug 
monitor or trap handler. It raises a breakpoint exception.

- Action: Standard behavior is to trap to the current privilege 
  mode's trap handler.
-/
def ebreak : ProgM Unit :=
  append_one_instr $ .system .ebreak

/--
Supervisor-mode Trap Return.

Returns from a trap handler in Supervisor mode. It restores the 
previous privilege level and the program counter from the `sstatus` 
and `sepc` registers.

- Action: Sets PC to `sepc`, restores `sstatus.SPP` to the current 
  privilege level, and updates interrupt-enable bits.
-/
def sret : ProgM Unit :=
  append_one_instr $ .system .sret

/--
Machine-mode Trap Return.

Returns from a trap handler in Machine mode. It restores the 
architectural state using the `mstatus` and `mepc` registers.

- Action: Sets PC to `mepc`, restores privilege mode from `mstatus.MPP`, 
  and restores the previous interrupt-enable state.
-/
def mret : ProgM Unit :=
  append_one_instr $ .system .mret

/--
Wait for Interrupt.

Provides a hint to the processor that the current hart can be 
stalled until an interrupt occurs. This is used to save power 
when the OS has no tasks to perform.

- Action: The hart may stop executing instructions until an 
  enabled interrupt becomes pending.
-/
def wfi : ProgM Unit :=
  append_one_instr $ .system .wfi

/--
Supervisor Memory-Management Fence.

Synchronizes updates to in-memory page tables with the hardware's 
address-translation lookaside buffers (TLBs). This ensures that 
subsequent implicit memory accesses (like instruction fetches or 
loads) use the updated translation state.

- Action: Flushes local TLBs and orders memory stores to page 
  tables before subsequent address translations.
-/
def sfence_vma : ProgM Unit :=
  append_one_instr $ .system .sfence_vma


-- Pseudo-instructions
def label (imm : Imm) : ProgM Unit := append_one_instr $ .label imm

--def label_type (s : String) : ProgM Unit := append_one_instr $ .label s

def comment (s : String) : ProgM Unit := append_one_instr $ .comment s
def li (rd : Reg) (imm : BitVec 64) : ProgM Unit := append_one_instr $ .li rd imm
def la (rd : Reg) (label : Imm) : ProgM Unit := append_one_instr $ .la rd label
def ret : ProgM Unit := append_one_instr .ret
def call (label : Imm) : ProgM Unit := append_one_instr $ .call label

end rv64gc

open rv64gc

syntax "//" str : term
macro_rules | `(// $s) => `(rv64gc.comment $s)

def Reg.push (reg : Reg) : ProgM Unit := do
  addi sp sp (Imm.num (-8))   -- decrement the stack pointer 8 bytes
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
      `(doElem| rv64gc.call (.lbl $(quote name_str)))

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
