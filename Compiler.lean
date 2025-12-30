namespace compiler

-- Source: arithmetic expressions
inductive Expr where
  | lit : Nat → Expr
  | add : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
deriving Repr

-- Target: stack machine instructions
inductive Instr where
  | push : Nat → Instr
  | add : Instr
  | mul : Instr
-- deriving Repr

instance : ToString Instr where
  toString
  | .push n => s!"push {n}"
  | .add => s!"+"
  | .mul => s!"*"


-- What an expression means: evaluate to a number
def Expr.eval : Expr → Nat
  | .lit n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

-- Compile expression to stack code
def Expr.compile : Expr → List Instr
  | .lit n => [.push n]
  | .add a b => a.compile ++ b.compile ++ [.add]
  | .mul a b => a.compile ++ b.compile ++ [.mul]

def e := (Expr.add (.lit 3) (Expr.add (.lit 3) (.lit 4)))
#eval e
def ec := e.compile
#eval ec

-- Execute stack code
def run (inst : List Instr) (stack : List Nat) : List Nat :=
  match inst, stack with
  | [], s => s
  | .push n :: tail, s => run tail (n :: s)
  | .add :: tail, a :: b :: rest => run tail ((a + b) :: rest)
  | .mul :: tail, a :: b :: rest => run tail ((a * b) :: rest)
  | _::is, stack => run is stack


#eval run ec []



-- Lemma: execution distributes over concatenation
theorem run_append (is js : List Instr) (s : List Nat) :
    run (is ++ js) s = run js (run is s) := by
  induction is generalizing s with
    sorry

-- THE THEOREM: the compiler is correct
-- Running compiled code pushes exactly the evaluated result
theorem compile_correct (e : Expr) (s : List Nat) :
    run (compile e) s = eval e :: s := by
  induction e generalizing s with
    sorry



end compiler
