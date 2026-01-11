import Lean
import Dsir.Types

-- DSIR: Domain Specific Intermediate Representation.


namespace rv64gc
open Reg

def ProgState.dirtyRegs (ps : ProgState) : List Reg :=
  List.filter (· != sp) $ -- don't mark `sp` as a dirty register
    List.eraseDups $
      List.flatten $
        ps.instructions.map Instr.get_dirty_regs

def ProgM.dirtyRegs : ProgM (List Reg) := ProgState.dirtyRegs <$> get

-- Add a string to the state and print a message
def append_instr (xs : List Instr) : ProgM Unit := modify
  fun (ps : ProgState) => { ps with instructions := ps.instructions ++ xs }

def append_one_instr (i : Instr) : ProgM Unit := append_instr [i]


-----------------------------------------------------------------------------
-- R-TYPE INSTRUCTIONS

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

-- load immediate
def li (rd : Reg) (imm : BitVec 64) : ProgM Unit := append_instr [
  .li rd imm,
  .comment s!"load immedate {imm} into register {rd}"
  ]

-- load address
def la (rd : Reg) (imm : Imm) : ProgM Unit := append_instr [
  .la rd imm, 
  .comment s!"load address {imm} into register {rd}"
  ] 

def ret : ProgM Unit := append_one_instr .ret
def call (label : Imm) : ProgM Unit := append_one_instr $ .call label

def section_bss : ProgM Unit := append_one_instr $ .section_bss
def align (p : Nat) := append_one_instr $ .align p 
def skip (b : Nat) := append_one_instr $ .skip b 
def raw (s : String) := append_one_instr $ .raw s
def nop : ProgM Unit := return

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

open Reg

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
        -- if cond == 0, jump to else branch
        rv64gc.beq $cond_reg zero (Imm.lbl $(quote else_label))
        
        -- the then block
        $then_block:doElem
        rv64gc.jal zero (Imm.lbl $(quote end_label)) -- jump to end_label

        -- the else branch
        rv64gc.label (Imm.lbl $(quote else_label)) 
        $else_block:doElem

        -- end label
        rv64gc.label (Imm.lbl $(quote end_label))
    )


syntax "@:" ident : doElem
macro_rules
  | `(doElem| @: $label_name ) => do
      let name_str : String := label_name.getId.toString
      `(doElem| do
         let $label_name : Imm := Imm.lbl $(quote name_str)
         label (Imm.lbl $(quote name_str)))


syntax "@while " ident doElem : doElem

macro_rules
  | `(doElem| @while $cond_reg $body) => do
    let loop_id ← Lean.Macro.addMacroScope `while_loop
    let loop_label : String := toLabelStr "loop" loop_id
 
    `(doElem| do
        -- 1. Create the loop entry point
        rv64gc.label (.lbl $(quote loop_label))

        -- use existing @if logic
        -- If cond != 0, execute body and goto loop_label; else nop
        @if $cond_reg 
          @then do
            $body:doElem
            rv64gc.jal zero (.lbl $(quote loop_label)) -- goto loop_label
          @else do
            rv64gc.nop -- Equivalent to an empty block
    )


def repeatM (n : Nat) (p : ProgM Unit) : ProgM Unit := do
    match n with
    | 0 => p
    | Nat.succ m => p; repeatM m p

def myprog2 := func "fact" $ do
  add t0 t0 t0
  @call fact

def myprog := func "myprog" $ do
  rvar ok t0 := 1         // "test boolean value"

  @while ok do 
    add t0 t0 t0
    add t0 t0 t0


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
    add t1 t1  t1
  
    


-- Preserved invariant principle.

-- int main() {
--     int state = 0; // Start Closed
--     int event;

--     printf("Garage Door System (0: Closed, 1: Opening, 2: Open, 3: Closing)\n");
    
--     while (1) {
--         printf("\nCurrent State: %d. Enter Event (0: Button, 1: Sensor): ", state);
--         if (scanf("%d", &event) != 1) break;

--         switch (state) {
--             case 0: // Closed
--                 if (event == 0) state = 1; 
--                 break;
--             case 1: // Opening
--                 if (event == 0) state = 2; // Fully opened
--                 break;
--             case 2: // Open
--                 if (event == 0) state = 3;
--                 break;
--             case 3: // Closing
--                 if (event == 0) state = 0; // Fully closed
--                 else if (event == 1) state = 1; // Safety: reopen
--                 break;
--         }
--     }
--     return 0;
-- }


def state_machine1 := do
  rvar state t0 := 0 // "start closed"
  rvar event t1 := 0
  
  --     printf("Garage Door System (0: Closed, 1: Opening, 2: Open, 3: Closing)\n");
      
  --     while (1) {
    
  --         printf("\nCurrent State: %d. Enter Event (0: Button, 1: Sensor): ", state);
  --         if (scanf("%d", &event) != 1) break    ;
  
  --         switch (state) {
  --             case 0: // Closed
  --                 if (event == 0) state = 1; 
  --                 break;
  --             case 1: // Opening
  --                 if (event == 0) state = 2; // Fully opened
  --                 break;
  --             case 2: // Open
  --                 if (event == 0) state = 3;
  --                 break;
  --             case 3: // Closing
  --                 if (event == 0) state = 0; // Fully closed
  --                 else if (event == 1) state = 1; // Safety: reopen
  --                 break;
  --         }
  --     }
  --     return 0;
  -- }




end rv64gc
