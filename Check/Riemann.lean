import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finset.Functor
import Mathlib.Data.Real.CompleteField
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Cases
import Small.Riemann

/-!
### Our prelude-only statement of Riemann matches Mathlib's
-/

open Classical
open Set
noncomputable section

variable {α α' β β' : Type}

/-!
### Generic utilities
-/

/-- `Small.nat` is `NatCast` -/
@[simp] lemma Small.nat_eq [Semiring α] {n : ℕ} : Small.nat n = (n : α) := by
  induction n with
  | zero => simp only [nat, Nat.cast_zero]
  | succ n h => simp only [nat, h, Nat.cast_add, Nat.cast_one]

/-- `Small.pow` is `Pow` -/
@[simp] lemma Small.pow_eq [Monoid α] {x : α} {n : ℕ} : Small.pow x n = x ^ n := by
  induction n with
  | zero => simp only [pow, pow_zero]
  | succ n h => simp only [pow, h, pow_succ']

/-- Typeclass for equivalent conversion to Mathlib -/
class ToM (α : Type) (α' : outParam Type) : Type where
  toM : α ≃ α'

export ToM (toM)

instance Pi.instToM [ToM α α'] [ToM β β'] : ToM (α → β) (α' → β') where
  toM := toM.piCongr fun _ ↦ toM

@[simp] lemma Pi.toM_symm_apply [ToM α α'] [ToM β β'] (f : α' → β') (x : α) :
    (toM : (α → β) ≃ (α' → β')).symm f x = toM.symm (f (toM x)) := rfl

@[simp] lemma Pi.toM_apply [ToM α α'] [ToM β β'] (f : α → β) :
    toM f = fun x ↦ toM (f (toM.symm x)) := by
  ext x
  simp only [toM, Equiv.piCongr, Equiv.piCongrLeft, Equiv.symm_symm, Equiv.piCongrLeft'_symm,
    Equiv.trans_apply, Equiv.piCongrLeft'_apply, Equiv.piCongrRight_apply, map_apply]

lemma toM_forall [ToM α α'] {p : α → Prop} : (∀ a, p a) ↔ ∀ a', p (toM.symm a') := by
  constructor
  · intro h a'
    simpa only using h (toM.symm a')
  · intro h a
    simpa only [Equiv.symm_apply_apply] using h (toM a)

lemma toM_exists [ToM α α'] {p : α → Prop} : (∃ a, p a) ↔ ∃ a', p (toM.symm a') := by
  constructor
  · intro ⟨a', h⟩
    exact ⟨toM a', by simpa only [Equiv.symm_apply_apply]⟩
  · intro ⟨a, h⟩
    exact ⟨toM.symm a, by simpa only [Equiv.symm_apply_apply]⟩

/-!
### Our real numbers match Mathlib's
-/

variable {R : Type} [Small.Real R]

/-- `Small.Real` implies `Field` -/
instance : Field R := Field.ofMinimalAxioms R
  (add_assoc := Small.Real.add_assoc)
  (zero_add := Small.Real.zero_add)
  (neg_add_cancel := Small.Real.neg_add_cancel)
  (mul_assoc := Small.Real.mul_assoc)
  (mul_comm := Small.Real.mul_comm)
  (one_mul := Small.Real.one_mul)
  (mul_inv_cancel := Small.Real.mul_inv_cancel)
  (inv_zero := Small.Real.inv_zero)
  (left_distrib := Small.Real.mul_add)
  (exists_pair_ne := ⟨_, _, Small.Real.zero_ne_one⟩)

/-- `Small.Real` implies `LinearOrder` -/
instance : LinearOrder R where
  le_refl := Small.Real.le_refl
  le_trans := Small.Real.le_trans
  le_antisymm := Small.Real.le_antisymm
  le_total := Small.Real.le_total
  toDecidableLE _ := Classical.decPred _
  lt_iff_le_not_ge a b := by
    rcases Small.Real.le_total a b with h | h
    all_goals simp [← Small.Real.not_le, h]

/-- The ordering is compatible with arithmetic -/
lemma Small.Real.zero_le_one : (0 : R) ≤ 1 := by
  rcases le_total (0 : R) 1 with le | le
  · exact le
  · replace le := Small.Real.add_le_add_right (-1 : R) _ _ le
    simp only [neg_add_cancel, add_zero] at le
    replace le := Small.Real.mul_le_mul_of_nonneg_left _ _ _ le le
    simpa only [mul_zero, mul_neg, mul_one, neg_neg] using le
lemma Small.Real.mul_lt_mul_of_pos_left {a b c : R} : 0 < a → b < c → a * b < a * c := by
  intro a0 bc
  contrapose bc
  simp only [not_lt] at bc ⊢
  have i0 : 0 ≤ a⁻¹ := by
    have h := Small.Real.zero_le_one (R := R)
    contrapose h
    simp only [not_le] at h ⊢
    apply Small.Real.zero_ne_one.symm.lt_of_le
    simpa only [mul_inv_cancel₀ a0.ne', mul_zero] using
      Small.Real.mul_le_mul_of_nonneg_left a _ _ h.le a0.le
  simpa only [← mul_assoc, inv_mul_cancel₀ a0.ne', one_mul] using
    Small.Real.mul_le_mul_of_nonneg_left a⁻¹ _ _ bc i0
instance : IsStrictOrderedRing R where
  add_le_add_right a b ab c := Small.Real.add_le_add_right c a b ab
  add_le_add_left a b ab c := by simp only [add_comm _ c, Small.Real.add_le_add_right c a b ab]
  le_of_add_le_add_left a b c le := by
    simpa only [neg_add_cancel_left] using Small.Real.add_le_add_right (-a) _ _ le
  zero_le_one := Small.Real.zero_le_one
  mul_lt_mul_of_pos_left _ a0 _ _ bc := Small.Real.mul_lt_mul_of_pos_left a0 bc
  mul_lt_mul_of_pos_right a a0 _ _ bc := by
    simp only [mul_comm _ a, Small.Real.mul_lt_mul_of_pos_left a0 bc]

/-- `Small.Real` implies conditional completeness -/
instance : SupSet R where
  sSup s := if h : (∃ a, a ∈ s) ∧ ∃ b, ∀ a, s a → a ≤ b then
    choose (Small.Real.completeness s h.1 h.2) else 0
instance : InfSet R where
  sInf s := -sSup ((fun a ↦ -a) '' s)
lemma Small.Real.le_csSup : ∀ (s : Set R) a, BddAbove s → a ∈ s → a ≤ sSup s := by
  intro s a bdd m
  have h := choose_spec (Small.Real.completeness s ⟨a, m⟩ bdd)
  have c : (∃ a, a ∈ s) ∧ ∃ b, ∀ (a : R), s a → a ≤ b := ⟨⟨_, m⟩, bdd⟩
  simp only [sSup, c, and_self, ↓reduceDIte]
  exact h.1 _ m
lemma Small.Real.csSup_le : ∀ (s : Set R) a, s.Nonempty → a ∈ upperBounds s → sSup s ≤ a := by
  intro s a ne hi
  have h := choose_spec (Small.Real.completeness s ne ⟨_, hi⟩)
  have c : (∃ a, a ∈ s) ∧ ∃ b, ∀ (a : R), s a → a ≤ b := ⟨ne, _, hi⟩
  simp only [sSup, c, and_self, ↓reduceDIte]
  exact h.2 _ hi
lemma Small.Real.csSup_of_not_bddAbove : ∀ (s : Set R), ¬BddAbove s → sSup s = sSup ∅ := by
  intro s bdd
  simp only [sSup, mem_empty_iff_false, exists_const, false_and, ↓reduceDIte, dite_eq_right_iff,
    forall_and_index, forall_exists_index]
  intro x m y b
  simpa only using bdd ⟨_, b⟩
instance : ConditionallyCompleteLinearOrder R where
  le_csSup := Small.Real.le_csSup
  csSup_le := Small.Real.csSup_le
  csSup_of_not_bddAbove := Small.Real.csSup_of_not_bddAbove
  csInf_le s a bdd m := by
    have h := Small.Real.le_csSup ((fun a ↦ -a) '' s) (-a) ?_ ?_
    · simpa only [neg_le, sInf] using h
    · obtain ⟨a, bdd⟩ := bdd
      refine ⟨-a, fun b m ↦ ?_⟩
      simp only [image_neg_eq_neg, mem_neg, le_neg (b := a)] at m ⊢
      exact bdd m
    · simpa only [image_neg_eq_neg, mem_neg, neg_neg]
  le_csInf s a ne lo := by
    have h := Small.Real.csSup_le ((fun a ↦ -a) '' s) (-a) ?_ ?_
    · simpa only [sInf, le_neg] using h
    · obtain ⟨b, m⟩ := ne
      exact ⟨-b, by simpa only [image_neg_eq_neg, mem_neg, neg_neg]⟩
    · intro b m
      simp only [le_neg (b := a)]
      exact lo (by simpa only [image_neg_eq_neg, mem_neg] using m)
  csInf_of_not_bddBelow s bdd := by
    simp only [sInf, neg_inj, image_empty]
    apply Small.Real.csSup_of_not_bddAbove
    refine fun ⟨x, hi⟩ ↦ bdd ⟨-x, ?_⟩
    simpa only [lowerBounds, mem_setOf_eq, neg_le (a := x), upperBounds, image_neg_eq_neg,
      mem_neg, forall_neg_mem] using hi
  le_total := LinearOrder.le_total
  toDecidableLE := LinearOrder.toDecidableLE

/-- `Small.Real` implies `ConditionallyCompleteLinearOrderedField` -/
instance : ConditionallyCompleteLinearOrderedField R where

/-- If `Small.Real R`, `R` is ordered-field isomorphic to `ℝ` -/
def Small.Real.iso {R : Type} [Small.Real R] : R ≃+*o ℝ :=
  LinearOrderedField.inducedOrderRingIso R ℝ

instance : ToM R ℝ where
  toM := Small.Real.iso.toEquiv

lemma Small.Real.iso_apply (x : R) : Small.Real.iso x = ToM.toM x := rfl
@[simp] lemma Small.Real.toM_zero : toM (0 : R) = 0 := by
  simp only [← Small.Real.iso_apply, map_zero]
@[simp] lemma Small.Real.toM_one : toM (1 : R) = 1 := by
  simp only [← Small.Real.iso_apply, map_one]
@[simp] lemma Small.Real.lt_iff {x y : R} : x < y ↔ toM x < toM y := by
  simp only [← iso_apply, map_lt_map_iff]
@[simp] lemma Small.Real.le_iff {x y : R} : x ≤ y ↔ toM x ≤ toM y := by
  simp only [← iso_apply, map_le_map_iff]
@[simp] lemma Small.Real.toM_add {x y : R} : toM (x + y) = toM x + toM y := by
  simp only [← iso_apply, map_add]
@[simp] lemma Small.Real.toM_sub {x y : R} : toM (x - y) = toM x - toM y := by
  simp only [← iso_apply, map_sub]
@[simp] lemma Small.Real.toM_mul {x y : R} : toM (x * y) = toM x * toM y := by
  simp only [← iso_apply, map_mul]
@[simp] lemma Small.Real.toM_div {x y : R} : toM (x / y) = toM x / toM y := by
  simp only [← iso_apply, map_div₀]
@[simp] lemma Small.Real.toM_inv {x : R} : toM x⁻¹ = (toM x)⁻¹ := by
  simp only [← iso_apply, map_inv₀]
@[simp] lemma Small.Real.toM_pow {x : R} {n : ℕ} : toM (x ^ n) = toM x ^ n := by
  simp only [← iso_apply, map_pow]
@[simp] lemma Small.Real.toM_natCast {n : ℕ} : toM (n : R) = n := by
  simp only [← iso_apply, map_natCast]
@[simp] lemma Small.Real.toM_two : toM (2 : R) = 2 := by
  have e : (2 : R) = 1 + 1 := by norm_num
  simp only [e, toM_add]
  norm_num

/-!
### A copy of `ℝ` so that type classes don't get confused when we port across from Mathlib
-/

/-- `ℝ` satisfies `Small.Real`. We prove this but don't mark it as an instance so that
simplification stops once we reach Mathlib's `ℝ`.  -/

@[ext] structure SReal where x : ℝ

instance SReal.instReal : Small.Real SReal where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.x + y.x⟩
  neg x := ⟨-x.x⟩
  mul x y := ⟨x.x * y.x⟩
  inv x := ⟨x.x⁻¹⟩
  lt x y := x.x < y.x
  le x y := x.x ≤ y.x
  add_assoc _ _ _ := by simp only [SReal.ext_iff]; apply add_assoc
  add_comm _ _ := by simp only [SReal.ext_iff]; apply add_comm
  zero_add _ := by simp only [SReal.ext_iff]; apply zero_add
  neg_add_cancel _ := by simp only [SReal.ext_iff]; apply neg_add_cancel
  mul_assoc _ _ _ := by simp only [SReal.ext_iff]; apply mul_assoc
  mul_comm _ _ := by simp only [SReal.ext_iff]; apply mul_comm
  mul_zero _ := by simp only [SReal.ext_iff]; apply mul_zero
  one_mul a := by simp only [SReal.ext_iff]; apply one_mul
  zero_ne_one := by simp only [ne_eq, SReal.ext_iff]; exact zero_ne_one
  mul_inv_cancel _ a0 := by simp only [SReal.ext_iff, ne_eq] at a0 ⊢; apply mul_inv_cancel₀ a0
  mul_add a b c := by simp only [SReal.ext_iff]; apply mul_add
  inv_zero := by simp only [SReal.ext_iff]; apply inv_zero
  le_refl _ := by apply le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := by simp only [SReal.ext_iff]; apply le_antisymm
  le_total a b := by apply le_total
  add_le_add_right a _ _ bc := add_le_add_right bc _
  mul_le_mul_of_nonneg_left _ _ _ bc a0 := mul_le_mul_of_nonneg_left bc a0
  not_le _ _ := not_le
  completeness p ne bdd := by
    obtain ⟨x,px⟩ := ne
    obtain ⟨b,bdd⟩ := bdd
    have ne : ∃ x : ℝ, (fun x ↦ p ⟨x⟩) x := ⟨x.x, px⟩
    have bdd : ∃ b : ℝ, ∀ (a : ℝ), p ⟨a⟩ → a ≤ b := ⟨b.x, fun a ↦ bdd ⟨a⟩⟩
    obtain ⟨l,up,lo⟩ := Real.exists_isLUB ne bdd
    refine ⟨⟨l⟩, fun _ ↦ by apply up, fun b a ↦ ?_⟩
    apply lo
    exact fun x ↦ by apply a

/-!
### Our complex numbers match Mathlib's
-/

-- Extra arithmetic operations on `Small.Complex`
def Small.Complex.conj (z : Small.Complex R) : Small.Complex R := ⟨z.re, -z.im⟩

-- Definition lemmas for `Small.Complex` arithmetic
lemma Small.Complex.zero_def : (0 : Small.Complex R) = ⟨0, 0⟩ := rfl
lemma Small.Complex.one_def : (1 : Small.Complex R) = ⟨1, 0⟩ := rfl
lemma Small.Complex.add_def (z w : Small.Complex R) : z + w = ⟨z.re + w.re, z.im + w.im⟩ := rfl
lemma Small.Complex.sub_def (z w : Small.Complex R) : z - w = ⟨z.re - w.re, z.im - w.im⟩ := rfl
lemma Small.Complex.mul_def (z w : Small.Complex R) :
    z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := rfl
lemma Small.Complex.neg_def (z : Small.Complex R) : -z = ⟨-z.re, -z.im⟩ := rfl
lemma Small.Complex.inv_def (z : Small.Complex R) : z⁻¹ = ⟨z.re / z.normSq, -z.im / z.normSq⟩ := rfl

/-- `Small.Complex` is ring-isomorphic to `ℂ` -/
def Small.Complex.iso : Small.Complex R ≃+* ℂ where
  toFun := fun ⟨re, im⟩ ↦ ⟨toM re, toM im⟩
  invFun := fun ⟨re, im⟩ ↦ ⟨toM.symm re, toM.symm im⟩
  map_add' x y := by
    simp only [Real.toM_add, Complex.ext_iff, Complex.add_re, Complex.add_im, and_self]
  map_mul' x y := by simp only [← sub_eq_add_neg, Real.toM_sub, Real.toM_mul, Real.toM_add,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im, and_self]
  left_inv x := by simp only [Equiv.symm_apply_apply]
  right_inv x := by simp only [Equiv.apply_symm_apply, Complex.eta]

instance : ToM (Small.Complex R) ℂ where
  toM := Small.Complex.iso.toEquiv

/-- And it is a field! -/
instance Small.Complex.instField : Field (Small.Complex R) :=
  Field.ofMinimalAxioms (Small.Complex R)
    (add_assoc := by intro a b c; simp only [← iso.apply_eq_iff_eq, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, map_add, add_assoc])
    (zero_add := by intro a; simp only [zero_def, add_def, zero_add])
    (neg_add_cancel := by intro a; simp only [neg_def, add_def, neg_add_cancel, neg_def, zero_def])
    (mul_assoc := by intro a b c; simp only [← iso.apply_eq_iff_eq, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, map_mul, mul_assoc])
    (mul_comm := by intro a b; simp only [← iso.apply_eq_iff_eq, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, map_mul, mul_comm])
    (one_mul := by intro a; simp [one_def, mul_def, one_mul])
    (mul_inv_cancel := by
      intro a a0
      simp only [inv_def, normSq, mul_def, one_def, mk.injEq]
      ring_nf
      rw [← add_mul, mul_inv_cancel₀]
      · simp only [and_self]
      · contrapose a0
        rcases a with ⟨x, y⟩
        rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
          sq_eq_zero_iff] at a0
        simpa only [zero_def, mk.injEq] using a0)
    (inv_zero := by simp only [zero_def, inv_def, zero_div, neg_zero])
    (left_distrib := by intro a b c; simp only [← iso.apply_eq_iff_eq, RingEquiv.toEquiv_eq_coe,
      EquivLike.coe_coe, map_mul, map_add, left_distrib])
    (exists_pair_ne := ⟨0, 1, by simp [zero_def, one_def]⟩)

@[simp] lemma Small.Complex.toM_normSq (z : Small.Complex R) :
    toM z.normSq = (toM z).normSq := by
  simp only [normSq, Real.toM_add, Real.toM_mul]
  rfl

lemma Small.Complex.iso_apply (x : Complex R) : iso x = ToM.toM x := rfl
@[simp] lemma Small.Complex.toM_zero : toM (0 : Complex R) = 0 := by
  simp only [← iso_apply, map_zero]
@[simp] lemma Small.Complex.toM_one : toM (1 : Complex R) = 1 := by
  simp only [← iso_apply, map_one]
@[simp] lemma Small.Complex.toM_add {z w : Complex R} : toM (z + w) = toM z + toM w := by
  simp only [← iso_apply, map_add]
@[simp] lemma Small.Complex.toM_sub {z w : Complex R} : toM (z - w) = toM z - toM w := by
  simp only [← iso_apply, map_sub]
@[simp] lemma Small.Complex.toM_mul {z w : Complex R} : toM (z * w) = toM z * toM w := by
  simp only [← iso_apply, map_mul]
@[simp] lemma Small.Complex.toM_div {z w : Complex R} : toM (z / w) = toM z / toM w := by
  simp only [← iso_apply, map_div₀]
@[simp] lemma Small.Complex.toM_neg {z : Complex R} : toM (-z) = -(toM z) := by
  simp only [← iso_apply, map_neg]
@[simp] lemma Small.Complex.toM_inv {z : Complex R} : toM z⁻¹ = (toM z)⁻¹ := by
  simp only [← iso_apply, map_inv₀]
@[simp] lemma Small.Complex.toM_re {z : Complex R} : toM z.re = (toM z).re := rfl
@[simp] lemma Small.Complex.toM_im {z : Complex R} : toM z.im = (toM z).im := rfl
@[simp] lemma Small.Complex.toM_mk {x y : R} : toM (⟨x,y⟩ : Complex R) = ⟨toM x, toM y⟩ := rfl
@[simp] lemma Small.Complex.toM_natCast {n : ℕ} : toM (n : Complex R) = n := by
  simp only [← iso_apply, map_natCast]
@[simp] lemma Small.Complex.toM_two : toM (2 : Complex R) = 2 := by
  have e : (2 : Complex R) = 1 + 1 := by norm_num
  simp only [e, toM_add]
  norm_num

/-!
### Our zeta functions match Mathlib's
-/

lemma differentiableAt_iff_hasDerivAt {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℂ f z ↔ ∃ f', HasDerivAt f f' z :=
  ⟨fun df ↦ ⟨deriv f z, df.hasDerivAt⟩, fun ⟨_, df⟩ ↦ df.differentiableAt⟩

@[bound] public alias ⟨_, Bound.sqrt_pos⟩ := Real.sqrt_pos

@[simp] lemma Small.differentiableAt_iff {f : Complex R → Complex R} {z : Complex R} :
    Small.DifferentiableAt f z ↔ _root_.DifferentiableAt ℂ (toM f) (toM z) := by
  generalize hg : toM f = g
  replace hg : f = toM.symm g := by simp only [← hg, Equiv.symm_apply_apply]
  generalize hz : toM z = z
  simp only [DifferentiableAt, Real.lt_iff, Real.toM_zero, Real.le_iff, Complex.toM_normSq,
    Complex.toM_sub, Complex.toM_mul, Real.toM_mul, toM_forall, Equiv.apply_symm_apply, toM_exists,
    differentiableAt_iff_hasDerivAt, hasDerivAt_iff_tendsto,
    Metric.tendsto_nhds_nhds, hg, Pi.toM_symm_apply, Complex.toM_add, Equiv.apply_symm_apply,
    smul_eq_mul, dist_zero_right, norm_mul, norm_inv, norm_norm, hz]
  refine exists_congr fun f' ↦ ?_
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · intro ε ε0
    obtain ⟨δ, δ0, h⟩ := h (ε ^ 2 / 2) (by bound)
    refine ⟨Real.sqrt δ, by bound, fun w wz ↦ ?_⟩
    rw [← sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by bound), dist_eq_norm,
      Complex.sq_norm] at wz
    specialize h (w - z) wz.le
    simp only [add_sub_cancel, mul_comm f', ← Complex.sq_norm] at h
    by_cases wz0 : w - z = 0
    · simpa only [wz0, norm_zero, inv_zero, zero_mul, sub_zero]
    · rw [← div_eq_inv_mul, div_lt_iff₀ (norm_pos_iff.mpr wz0), ← sq_lt_sq₀ (by bound) (by bound),
        mul_pow]
      exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by bound) (by positivity))
  · intro ε ε0
    obtain ⟨δ, δ0, h⟩ := h ε.sqrt (by bound)
    refine ⟨δ ^ 2 / 2, by bound, fun w wz ↦ ?_⟩
    simp only [← Complex.sq_norm, dist_eq_norm, mul_comm f'] at wz h ⊢
    replace wz : ‖w + z - z‖ < δ := by
      rw [add_sub_cancel_right, ← sq_lt_sq₀ (by bound) (by bound)]
      exact lt_of_le_of_lt wz (by bound)
    specialize h wz
    rw [← Real.sq_sqrt ε0.le, ← mul_pow, sq_le_sq₀ (by bound) (by bound)]
    by_cases w0 : w = 0
    · simp only [w0, add_zero, sub_self, zero_mul, norm_zero, mul_zero, le_refl]
    · simp only [add_comm w z, add_sub_cancel_left, ← div_eq_inv_mul,
        div_lt_iff₀ (norm_pos_iff.mpr w0)] at h
      exact h.le

/-- Removing a singleton doesn't separate the complex plane -/
theorem Complex.isPreconnected_compl_singleton {c : ℂ} : IsPreconnected {c}ᶜ := by
  have e : {c}ᶜ  = (fun p : ℝ × ℝ ↦ c + p.1 * Complex.exp (p.2 * Complex.I)) '' Ioi 0 ×ˢ univ := by
    apply Set.ext; intro z
    simp only [mem_compl_iff, mem_singleton_iff, mem_image, mem_prod, mem_Ioi, mem_univ, and_true,
      Prod.exists, exists_and_left]
    constructor
    · intro zc
      refine ⟨‖z - c‖, by simpa [sub_eq_zero], Complex.arg (z - c), ?_⟩
      simp only [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    · intro ⟨s, s0, t, e⟩
      simp only [← e, add_eq_left, mul_eq_zero, Complex.exp_ne_zero, or_false,
        Complex.ofReal_eq_zero]
      exact s0.ne'
  rw [e]
  apply IsPreconnected.image
  · exact isPreconnected_Ioi.prod isPreconnected_univ
  · fun_prop

/-- We recognise Mathlib's `ζ` as a zeta function -/
def zeta_riemannZeta : Small.Zeta (toM.symm riemannZeta : Small.Complex R → Small.Complex R) where
  rpow n x := toM.symm ((n : ℝ) ^ toM x)
  rpow_nonneg n x := by simp [Real.rpow_nonneg]
  rpow_correct n p q q0 := by
    simp only [Small.nat_eq, Small.Real.toM_mul, Small.Real.toM_natCast, Small.Real.toM_inv,
      Small.pow_eq, Nat.cast_pow, ← toM.apply_eq_iff_eq, Small.Real.toM_pow, Equiv.apply_symm_apply]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by bound), mul_assoc, inv_mul_cancel₀ (by simpa),
      mul_one, Real.rpow_natCast]
  series := by
    simp only [Small.Real.lt_iff, Small.Real.toM_one, ne_eq, Small.nat_eq, Nat.exists_ne_zero,
      Nat.cast_add, Nat.cast_one, Small.Real.toM_zero, Pi.toM_symm_apply, Small.Complex.toM_mk,
      Small.Real.le_iff, Small.Complex.toM_normSq, Small.Complex.toM_sub, Equiv.apply_symm_apply,
      toM_forall, forall_exists_index, ← Complex.sq_norm]
    intro x x1 _ _ _ ε ε0
    generalize hz : (⟨x,0⟩ : ℂ) = z
    have hz' : z = x := by simp [← hz, Complex.ext_iff]
    have h := HurwitzZeta.hasSum_nat_cosZeta 0 (s := ⟨x,0⟩) x1
    simp only [HasSum, mul_zero, zero_mul, Real.cos_zero, Complex.ofReal_one, hz, one_div,
      SummationFilter.unconditional_filter, QuotientAddGroup.mk_zero, HurwitzZeta.cosZeta_zero,
      Metric.tendsto_nhds, Filter.eventually_atTop, ge_iff_le, Finset.le_eq_subset,
      dist_eq_norm] at h
    obtain ⟨s, h⟩ := h ε.sqrt (by bound)
    obtain ⟨N, Ns⟩ := s.exists_le
    refine ⟨N, fun n Nn ↦ ?_⟩
    rw [← Real.sq_sqrt ε0.le, sq_le_sq₀ (by bound) (by bound), norm_sub_rev]
    convert (h (Finset.range (n + 1)) (by intro k m; simp [le_trans (Ns _ m) Nn])).le
    clear N Ns Nn
    induction' n with n h
    · simp only [Small.zetaSeries, Small.Complex.toM_zero, zero_add, Finset.range_one,
        Finset.sum_singleton, CharP.cast_eq_zero, zero_eq_inv, ← hz]
      rw [Complex.zero_cpow]
      simp only [ne_eq, Complex.ext_iff, Complex.zero_re, Complex.zero_im, and_true]
      linarith
    · rw [Finset.sum_range_succ, Small.zetaSeries, Small.Complex.toM_add, h]
      simp only [hz', Equiv.apply_symm_apply, Small.Complex.toM_mk,
        Small.Real.toM_inv, Small.Real.toM_zero, add_right_inj, ← Complex.ofReal_natCast]
      rw [← Complex.ofReal_cpow (by simp; linarith)]
      simp [Complex.ext_iff]
  analytic z z1 := by
    simp only [ne_eq, ← toM.apply_eq_iff_eq, Small.Complex.toM_one] at z1
    simp only [Small.differentiableAt_iff, Equiv.apply_symm_apply, differentiableAt_riemannZeta z1]

/-- Swap one `Zeta`'s `rpow` for another -/
lemma Small.Zeta.rpow_eq {ζ0 ζ1 : Complex R → Complex R} (Z0 : Zeta ζ0) (Z1 : Zeta ζ1) {x : R}
    (rat : ∃ p q : Nat, q ≠ 0 ∧ x = nat p * (nat q)⁻¹) (n : ℕ) :
    zetaSeries Z0.rpow x n = zetaSeries Z1.rpow x n := by
  obtain ⟨p,q,q0,e⟩ := rat
  simp only [e, nat_eq]
  induction' n with n h
  · simp [zetaSeries]
  · simp only [zetaSeries, h, add_right_inj, Complex.mk.injEq, inv_inj, and_true]
    have h0 := Z0.rpow_correct (n + 1) p q q0
    have h1 := Z1.rpow_correct (n + 1) p q q0
    simp only [nat_eq, pow_eq, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at h0 h1
    generalize hy0 : (Z0.rpow (n + 1) (↑p * (↑q)⁻¹)) = y0 at h0
    generalize hy1 : (Z1.rpow (n + 1) (↑p * (↑q)⁻¹)) = y1 at h1
    have y0n : 0 ≤ y0 := by simp only [← hy0, Z0.rpow_nonneg]
    have y1n : 0 ≤ y1 := by simp only [← hy1, Z1.rpow_nonneg]
    simp only [Real.le_iff, Real.toM_zero] at y0n y1n
    have e0 := Real.pow_rpow_inv_natCast y0n q0
    have e1 := Real.pow_rpow_inv_natCast y1n q0
    simp only [← Small.Real.toM_pow, h0, h1] at e0 e1
    rw [← toM.apply_eq_iff_eq, ← e0, ← e1]

/-- All zeta functions are the same, by analytic continuation -/
lemma Zeta.same (ζ : Small.Complex R → Small.Complex R) (Z : Small.Zeta ζ) :
    ∀ z, z ≠ 1 → toM ζ z = riemannZeta z := by
  revert ζ
  simp only [ne_eq, Pi.toM_apply, toM_forall, Pi.toM_symm_apply, Equiv.apply_symm_apply]
  intro ζ Z
  set f : ℂ → ℂ := fun z ↦ ζ z - riemannZeta z
  suffices h : ∀ z, z ≠ 1 → f z = 0 by simpa [f, sub_eq_zero] using h
  have df : ∀ z, z ≠ 1 → DifferentiableAt ℂ f z := by
    intro z z1
    apply DifferentiableAt.sub
    · simpa only [Small.differentiableAt_iff, Equiv.apply_symm_apply] using
        Z.analytic (toM.symm z) (by simpa [← toM.apply_eq_iff_eq])
    · exact differentiableAt_riemannZeta z1
  have m : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (U := {1}ᶜ) ?_
    Complex.isPreconnected_compl_singleton m ?_
  · rw [Complex.analyticOnNhd_iff_differentiableOn isOpen_compl_singleton]
    intro z z1
    exact (df z z1).differentiableWithinAt
  · simp only [frequently_nhdsWithin_iff, frequently_nhds_iff]
    intro U U2 Uo
    obtain ⟨r, r0, rU⟩ := Metric.isOpen_iff.mp Uo _ U2
    obtain ⟨n, n0, nr⟩ := Real.exists_nat_pos_inv_lt r0
    have n0' : (n : ℝ) ≠ 0 := by simp only [ne_eq, Nat.cast_eq_zero, n0.ne', not_false_iff]
    refine ⟨2 + (n : ℂ)⁻¹, rU (by simp [nr]), ?_, by simp [n0.ne']⟩
    have n1 : (1 : R) < toM.symm (2 + (n : ℝ)⁻¹) := by simp; trans 2 + 0 <;> bound
    have rat : (∃ p q : ℕ, q ≠ 0 ∧ toM.symm (2 + (n : ℝ)⁻¹) =
        (Small.nat p : R) * (Small.nat q)⁻¹) := by
      refine ⟨2 * n + 1, n, n0.ne', ?_⟩
      simp [← toM.apply_eq_iff_eq, add_mul, mul_inv_cancel₀ n0', mul_assoc]
    have s0 := Z.series (toM.symm (2 + (n : ℝ)⁻¹)) n1 rat
    have s1 := zeta_riemannZeta.series (toM.symm (2 + (n : ℝ)⁻¹)) n1 rat
    simp only [Small.Real.lt_iff, Small.Real.toM_zero, Small.Real.le_iff, Small.Complex.toM_normSq,
      Small.Complex.toM_sub, toM_forall, Equiv.apply_symm_apply, Pi.toM_symm_apply,
      Small.Complex.toM_mk] at s0 s1
    simp only [f, ← norm_le_zero_iff]
    refine le_of_forall_pos_lt_add fun ε ε0 ↦ ?_
    obtain ⟨N0,s0⟩ := s0 ((ε / 4) ^ 2) (by bound)
    obtain ⟨N1,s1⟩ := s1 ((ε / 4) ^ 2) (by bound)
    set N := max N0 N1
    specialize s0 N (by omega)
    specialize s1 N (by omega)
    rw [← Complex.sq_norm, sq_le_sq₀ (by bound) (by bound), Z.rpow_eq zeta_riemannZeta rat] at s0
    rw [← Complex.sq_norm, sq_le_sq₀ (by bound) (by bound), norm_sub_rev] at s1
    have le := le_trans (norm_add_le _ _) (add_le_add s0 s1)
    simp only [Complex.mk_eq_add_mul_I, Complex.ofReal_add, Complex.ofReal_ofNat,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero, zero_mul, add_zero,
      sub_add_sub_cancel] at le ⊢
    linarith

/-- Our statement of the Riemann Hypothesis matches Mathlib's -/
theorem riemann_iff : Small.Riemann ↔ RiemannHypothesis := by
  simp only [Small.Riemann, Small.nat_eq, Nat.cast_ofNat, RiemannHypothesis, one_div]
  constructor
  · intro h z ζ0 non z1
    specialize h SReal (toM.symm riemannZeta) zeta_riemannZeta (toM.symm z)
      (by simpa [Pi.toM_apply, ← toM.apply_eq_iff_eq]) ?_ ?_
    · simp only [neg_mul, not_exists] at non
      intro n
      simp only [Nat.cast_mul, Nat.cast_ofNat, ne_eq, ← toM.apply_eq_iff_eq, Equiv.apply_symm_apply,
        Small.Complex.toM_neg, Small.Complex.toM_mul, Small.Complex.toM_two,
        Small.Complex.toM_natCast]
      induction' n with n _
      · simp only [CharP.cast_eq_zero, mul_zero, neg_zero]
        contrapose ζ0
        simp [ζ0, riemannZeta_zero]
      · simp
        apply non
    · simpa [ne_eq, ← toM.apply_eq_iff_eq]
    · simpa [← toM.apply_eq_iff_eq, Small.Real.toM_two] using h
  · intro h R inst
    simp only [toM_forall, Equiv.apply_symm_apply, Pi.toM_symm_apply]
    intro ζ Z z ζ0 non z1
    rw [← toM.apply_eq_iff_eq] at ζ0 ⊢
    simp only [Equiv.apply_symm_apply, Small.Complex.toM_zero, Small.Complex.toM_re,
      Small.Real.toM_inv, Small.Real.toM_two] at ζ0 ⊢
    have z1' : z ≠ 1 := by simpa [← toM.apply_eq_iff_eq] using z1
    refine h _ ?_ ?_ z1'
    · rw [← Zeta.same _ Z _ z1']
      simpa only [Equiv.apply_symm_apply]
    · simp only [neg_mul, not_exists]
      intro n
      specialize non (n + 1)
      simpa [← toM.apply_eq_iff_eq] using non
