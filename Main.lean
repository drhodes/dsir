import Asm

-- -- import Std.Data.Vector
-- -- import Std.Logic
-- -- import Std.Data.UInt

def myprog3 := func "myprog" $ do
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


-- The main loop
def main : IO Unit := do
  let (_, prog) ← runProg myprog2
  IO.println ".section .text"
  IO.println ".globl _start"
  IO.println "_start:"
  IO.println ".type _start, @function"

  for i in prog.instructions do
    match i with
      | .comment _ => IO.print s!" {toString i}"
      | _          => IO.print s!"\n{toString i}"
  IO.println "\n.size _start, . - _start"


-- def String.reverse (self : String) : String :=
--   self.

#check String



-- open UInt32

-- /--
-- A ring buffer with:
-- * capacity = 2^k
-- * unbounded (wrapping) read/write indices
-- -/
-- structure RingBuffer (α : Type) (k : Nat) where
--   buf   : Vector α (2^k)
--   read  : UInt32
--   write : UInt32

-- namespace RingBuffer

-- /-- Capacity as UInt32 -/
-- def capacity (k : Nat) : UInt32 :=
--   UInt32.ofNat (2^k)

-- /-- Mask an index to array range -/
-- def mask (k : Nat) (i : UInt32) : Nat :=
--   (i &&& (capacity k - 1)).toNat

-- /-- Number of elements currently in the buffer -/
-- def size (rb : RingBuffer α k) : UInt32 :=
--   rb.write - rb.read

-- def empty (rb : RingBuffer α k) : Bool :=
--   rb.read == rb.write

-- def full (rb : RingBuffer α k) : Bool :=
--   rb.size == capacity k

-- /--
-- Push a value.
-- Precondition: buffer not full.
-- -/
-- def push
--   (rb : RingBuffer α k)
--   (h : ¬ rb.full = true)
--   (x : α)
--   : RingBuffer α k :=

--   let idx : Nat := mask k rb.write
--   have h' : idx < 2^k := by
--     rw [mask]
--     simp [capacity]
--     -- We need to prove that `(rb.write &&& (UInt32.ofNat (2^k) - 1)).toNat < 2^k`
--     -- The result of a bitwise AND is always less than or equal to either of the operands.
--     -- In particular, `x &&& y ≤ y`.
--     apply lt_of_le_of_lt
--     · apply UInt32.toNat_le_toNat
--       apply UInt32.and_le_right
--     · simp [UInt32.toNat_sub, UInt32.toNat_ofNat, Nat.pow_succ]
--       apply Nat.sub_lt (Nat.pow_pos (by decide))
--       simp

--   let buf' := rb.buf.set ⟨idx, h'⟩ x

--   { buf   := buf'
--     read  := rb.read
--     write := rb.write + 1 }

-- /--
-- Shift (pop) a value.
-- Precondition: buffer not empty.
-- -/
-- def shift
--   (rb : RingBuffer α k)
--   (h : ¬ rb.empty = true)
--   : α × RingBuffer α k :=
-- by
--   let idx : Nat := mask k rb.read
--   let val := rb.buf.get ⟨idx, by
--     rw [mask]
--     simp [capacity]
--     apply lt_of_le_of_lt
--     · apply UInt32.toNat_le_toNat
--       apply UInt32.and_le_right
--     · simp [UInt32.toNat_sub, UInt32.toNat_ofNat, Nat.pow_succ]
--       apply Nat.sub_lt (Nat.pow_pos (by decide))
--       simp
--   ⟩
--   exact
--   ( val
--   , { buf   := rb.buf
--       read  := rb.read + 1
--       write := rb.write } )

-- end RingBuffer
