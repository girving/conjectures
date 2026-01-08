/-!
### A Prelude-only statement of Fermat's Last Theorem
-/

/- The statement of Fermat's Last Theorem. -/
def FLT : Prop :=
  ∀ (n a b c : Nat), 3 ≤ n → a ≠ 0 → b ≠ 0 →
    a ^ n + b ^ n ≠ c ^ n
