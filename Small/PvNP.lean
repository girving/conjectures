/-!
### A prelude-only statement of `P/poly ≠ NP/poly`

We state the `/poly` version because it allows us to work with finite circuits,
rather than worrying about Turing machines.
-/

/-- A Boolean circuit on `n` bits -/
inductive Circuit (n : Nat) : Type where
  | leaf : Fin n → Circuit n
  | nand : Circuit n → Circuit n → Circuit n

/-- Number of nodes in a circuit, not counting leaves -/
def Circuit.size {n : Nat} : Circuit n → Nat
  | .leaf _ => 0
  | .nand a b => a.size + b.size + 1

/-- Evaluate a circuit on given bits -/
def Circuit.eval {n : Nat} (c : Circuit n) (x : Fin n → Prop) : Prop := match c with
  | .leaf i => x i
  | .nand a b => ¬(a.eval x ∧ b.eval x)

/-- Concatenate two bit strings -/
def concat {n : Nat} (x y : Fin n → Prop) (i : Fin (n + n)) : Prop :=
  if h : i < n then x ⟨i, h⟩
  else y ⟨i - n, by omega⟩

/- The conjecture that `P/poly` is not equal to `NP/poly` -/
def P_poly_ne_NP_poly : Prop :=
  ∀ p : Nat,  -- For all polynomial slowdowns
  ∃ (n : Nat) (verify : Circuit (n + n)),  -- there is a verifier circuit
  ∀ search : Circuit n, search.size ≤ (verify.size + n) ^ p →  -- s.t. for all efficient searchers
  ∃ x, search.eval x ≠ ∃ y, verify.eval (concat x y)  -- s.t. `search ≠ verify` on some `x`
