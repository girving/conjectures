/-!
### A prelude-only statement of Fermat's Last Theorem
-/

namespace Small

/- The statement of Fermat's Last Theorem. -/
def Fermat : Prop :=
  ∀ (n a b c : Nat), 3 ≤ n → a ≠ 0 → b ≠ 0 →
    a ^ n + b ^ n ≠ c ^ n
