import Mathlib.NumberTheory.FLT.Basic
import Small.Fermat

/-!
### Our prelude-only statement of Fermat matches Mathlib's
-/

/-- Our statement of Fermat's Last Theorem matches Mathlib's -/
theorem fermat_iff : Small.Fermat ↔ FermatLastTheorem := by
  refine forall_congr' fun n ↦ ?_
  simp only [FermatLastTheoremFor, FermatLastTheoremWith, ← imp_forall_iff]
  refine forall_congr' fun n3 ↦ forall_congr' fun a ↦ forall_congr' fun a0 ↦ ?_
  refine forall_congr' fun b ↦ forall_congr' fun b0 ↦ forall_congr' fun c ↦ ?_
  simp only [ne_eq, Classical.imp_iff_left_iff]
  by_cases c0 : c = 0
  · have n0 : n ≠ 0 := by omega
    simp [c0, zero_pow n0, a0]
  · simp [c0]
