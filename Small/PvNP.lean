/-!
### A prelude-only statement of `P/poly ≠ NP/poly`

We state the `/poly` version because it allows us to work with finite circuits,
rather than worrying about Turing machines.
-/

/-- A Boolean circuit on `n` bits -/
inductive Circuit (n : Nat) : Type where
  | const : Bool → Circuit n
  | leaf : Fin n → Circuit n
  | nand : Circuit n → Circuit n → Circuit n

/-- Number of nodes in a circuit, not counting leaves or constants -/
def Circuit.size {n : Nat} : Circuit n → Nat
  | .const _ => 0
  | .leaf _ => 0
  | .nand a b => a.size + b.size + 1

/-- Evaluate a circuit on given bits -/
def Circuit.eval {n : Nat} (c : Circuit n) (x : Fin n → Prop) : Prop := match c with
  | .const b => b
  | .leaf i => x i
  | .nand a b => ¬(a.eval x ∧ b.eval x)

/-- Concatenate two bit strings -/
def concat {n : Nat} (x y : Fin n → Prop) (i : Fin (n + n)) : Prop :=
  if h : i < n then x ⟨i, h⟩
  else y ⟨i - n, by omega⟩

/- The conjecture that `P/poly` is not equal to `NP/poly` -/
def P_poly_ne_NP_poly : Prop :=
  ∃ k : Nat,  -- There is a verifier size bound
  ∃ verify : (n : Nat) → Circuit (n + n),  -- and a verifier family
  (∀ n, (verify n).size ≤ (n + 1) ^ k) ∧  -- where verifiers have polynomial size
  ∀ p : Nat,  -- such that for all search circuit size bounds
  ∃ n : Nat,  -- there exists a problem size
  ∀ search : Circuit n, search.size ≤ (n + 1) ^ p →  -- where all poly-size searchers
  ∃ x, search.eval x ≠ ∃ y, (verify n).eval (concat x y)  -- fail on some input
