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

  -- directives.
  | section_bss : Instr --  Switch to the Uninitialized Data section
  | section_text : Instr --  Switch to the Uninitialized Data section

  | align : (p : Nat) → Instr --  Align to an (2^p)-byte boundary
  | skip : (numBytes : Nat) → Instr --  Reserve `numBytes` of space
  | raw : (s : String) → Instr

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

structure Machine where
  stuff : ????

def Reg.inspect := ∀ r : Reg $  ∃ f : Reg → Int, f r ∈ Int64

axiom zero_is_zero : x0.contents = (0 : Int)

structure ProgState where
  instructions : List Instr
  machine : Unit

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

  -- Directives
  | .section_bss => ".section .bss" -- Switch to the Uninitialized Data section
  | .section_text => ".section .text" -- Switch to the Uninitialized Data section
  | .align p => s!".align {p}" -- Align to an (2^p)-byte boundary
  | .skip b => s!".skip {b}" -- Reserve `numBytes` of space
  | .raw s => s

-- Define our Monad Stack: State + IO
abbrev ProgM := StateT ProgState IO
