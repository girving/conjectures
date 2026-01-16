/-!
### A prelude-only statement of `P/poly ≠ NP/poly`

We state the `/poly` version because it allows us to work with finite circuits,
rather than worrying about Turing machines.
-/

namespace Small

/-- A Boolean circuit on `n` bits. Sharing of gates is implicit. -/
inductive Circuit (n : Nat) : Type where
  | const : Bool → Circuit n
  | leaf : Fin n → Circuit n
  | nand : Circuit n → Circuit n → Circuit n
  deriving DecidableEq

variable {n : Nat} {α : Type}

/-- List membership, since `List.Mem` is in `Init.Data.List.Basic`, not `Init.Prelude` -/
def bmem [DecidableEq α] (l : List α) (x : α) : Bool := match l with
  | [] => false
  | y :: l => if x = y then true else bmem l x

/-- Insert into a list viewed as a set -/
def binsert [DecidableEq α] (l : List α) (x : α) : List α :=
  if bmem l x then l else x :: l

/-- All subcircuits in a circuit -/
def Circuit.subs (c : Circuit n) (s : List (Circuit n)) : List (Circuit n) :=
  let s := binsert s c
  match c with
  | .const _ => s
  | .leaf _ => s
  | .nand a b => a.subs (b.subs s)

/-- Number of gates in a circuit -/
def Circuit.size (c : Circuit n) : Nat :=
  (c.subs []).length

/-- Evaluate a circuit on given bits -/
def Circuit.eval (c : Circuit n) (x : Fin n → Prop) : Prop := match c with
  | .const b => b
  | .leaf i => x i
  | .nand a b => ¬(a.eval x ∧ b.eval x)

/-- Concatenate two bit strings -/
def concat {n m : Nat} (x : Fin n → Prop) (y : Fin m → Prop) (i : Fin (n + m)) : Prop :=
  if h : i < n then x ⟨i, h⟩
  else y ⟨i - n, by omega⟩

/- The conjecture that `P/poly` is not equal to `NP/poly` -/
def Ppoly_ne_NPpoly : Prop :=
  ∃ k : Nat,  -- There is a verifier size bound
  ∃ verify : (n : Nat) → Circuit (n + n),  -- and a verifier family
  (∀ n, (verify n).size ≤ (n + 1) ^ k) ∧  -- where verifiers have polynomial size
  ∀ p : Nat,  -- such that for all search circuit size bounds
  ∃ n : Nat,  -- there exists a problem size
  ∀ search : Circuit n, search.size ≤ (n + 1) ^ p →  -- where all poly-size searchers
  ∃ x, search.eval x ≠ ∃ y, (verify n).eval (concat x y)  -- fail on some input
