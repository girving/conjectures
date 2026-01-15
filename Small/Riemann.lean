/-!
### A prelude-only statement of the Riemann Hypothesis

We express Riemann directly by building up complex numbers, topology, and analytic continuation,
rather than using one of the equivalences to a more elementary statement such as

  https://mathoverflow.net/questions/39944/collection-of-equivalent-forms-of-riemann-hypothesis

This is because

1. Many of the equivalent forms are equivalent only for subtle, unintuitive reasons.
2. The cleaner equivalent forms still require special functions (`sqrt, log, exp`), which is work.
3. It's nice to state the mathematically canonical version.
-/

namespace Small

/-- The real numbers are a complete, linearly ordered field -/
class Real (R : Type) : Type extends Zero R, One R, Add R, Neg R, Mul R, Inv R, LT R, LE R where
  -- We're an additive Abelian group
  add_assoc (a b c : R) : (a + b) + c = a + (b + c)
  add_comm (a b : R) : a + b = b + a
  zero_add (a : R) : 0 + a = a
  neg_add_cancel (a : R) : -a + a = 0
  -- We're a multiplicative commutative monoid on nonzeros
  mul_assoc (a b c : R) : (a * b) * c = a * (b * c)
  mul_comm (a b : R) : a * b = b * a
  mul_zero (a : R) : a * 0 = 0
  one_mul (a : R) : 1 * a = a
  zero_ne_one : (0 : R) ≠ 1
  mul_inv_cancel (a : R) : a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : R)⁻¹ = 0  -- Unnecessary, but makes Mathlib equivalence easier
  -- `+, *` are distributive
  mul_add (a b c : R) : a * (b + c) = a * b + a * c
  -- We have a linear order consistent with `+, *`
  le_refl (a : R) : a ≤ a
  le_trans (a b c : R) : a ≤ b → b ≤ c → a ≤ c
  le_antisymm (a b : R) : a ≤ b → b ≤ a → a = b
  le_total (a b : R) : a ≤ b ∨ b ≤ a
  add_le_add_right (a b c : R) : b ≤ c → a + b ≤ a + c
  mul_le_mul_of_nonneg_left (a b c : R) : b ≤ c → 0 ≤ a → a * b ≤ a * c
  not_le (a b : R) : ¬a ≤ b ↔ b < a
  -- Completeness: nonempty predicates with upper bounds have least upper bounds
  completeness (p : R → Prop) : (∃ a, p a) → (∃ b, ∀ a, p a → a ≤ b) → ∃ c,
    (∀ a, p a → a ≤ c) ∧ ∀ b, (∀ a, p a → a ≤ b) → c ≤ b

variable {R : Type} [Real R]

/-- Embedding of natural numbers -/
def nat {α : Type} [Zero α] [One α] [Add α] : Nat → α
  | 0 => 0
  | n + 1 => nat n + 1

/-- Natural powers -/
def pow {α : Type} [One α] [Mul α] (x : α) : Nat → α
  | 0 => 1
  | n + 1 => x * pow x n

/-- Complex numbers as pairs of reals -/
structure Complex (R : Type) [Real R] : Type where
  re : R
  im : R

-- Complex arithmetic
instance : Zero (Complex R) where zero := ⟨0, 0⟩
instance : One (Complex R) where one := ⟨1, 0⟩
instance : Add (Complex R) where add z w := ⟨z.re + w.re, z.im + w.im⟩
instance : Sub (Complex R) where sub z w := ⟨z.re + -w.re, z.im + -w.im⟩
instance : Mul (Complex R) where
  mul z w := ⟨z.re * w.re + -(z.im * w.im), z.re * w.im + z.im * w.re⟩
def Complex.normSq (z : Complex R) : R := z.re * z.re + z.im * z.im
instance : Neg (Complex R) where neg z := ⟨-z.re, -z.im⟩
instance : Inv (Complex R) where inv z := ⟨z.re * z.normSq⁻¹, -z.im * z.normSq⁻¹⟩

/-- Complex differentiability at a point -/
def DifferentiableAt (f : Complex R → Complex R) (z : Complex R) : Prop :=
  ∃ f' : Complex R, ∀ ε : R, 0 < ε → ∃ δ, 0 < δ ∧ ∀ w : Complex R,
    w.normSq ≤ δ → (f (z + w) - f z - f' * w).normSq ≤ ε * w.normSq

/-- Partial sums of the `ζ` series, along the real axis -/
def zetaSeries (rpow : Nat → R → R) (x : R) : Nat → Complex R
  | 0 => 0
  | n + 1 => zetaSeries rpow x n + ⟨(rpow (n + 1) x)⁻¹, 0⟩

/-- Zeta looks like `ζ` for rationals `x > 1`, and extends meromorphically. -/
structure Zeta (ζ : Complex R → Complex R) : Type where
  /-- Real powers of naturals, which must only be correct for rationals `p/q` -/
  rpow : Nat → R → R
  /-- `rpow` is nonnegative -/
  rpow_nonneg (n : Nat) (x : R) : 0 ≤ rpow n x
  /-- `rpow` is correct for nonnegative rationals -/
  rpow_correct (n p q : Nat) : q ≠ 0 → pow (rpow n (nat p * (nat q)⁻¹)) q = nat (n ^ p)
  /-- The zeta series converges to `ζ` for rationals `x > 1` -/
  series (x : R) : 1 < x → (∃ p q : Nat, q ≠ 0 ∧ x = nat p * (nat q)⁻¹) → ∀ ε, 0 < ε →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (ζ ⟨x, 0⟩ - zetaSeries rpow x n).normSq ≤ ε
  /-- `ζ z` is differentiable except at `1` (where it has a pole, but we skip that). -/
  analytic : ∀ z, z ≠ 1 → DifferentiableAt ζ z

/-- The Riemann hypothesis: nontrivial zeros of a zeta-like function have real part `1/2` -/
def Riemann : Prop :=
  ∀ (R : Type) [Real R] (ζ : Complex R → Complex R) (_ : Zeta ζ),
  ∀ z : Complex R, ζ z = 0 → (∀ n : Nat, z ≠ -nat (2 * n)) → z ≠ 1 → z.re = (nat 2)⁻¹
