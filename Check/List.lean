import Mathlib.Data.List.Basic

/-!
### List lemmas missing from Mathlib
-/

variable {α β : Type} {m : Type → Type} [Monad m] [LawfulMonad m]

/-- `List.map_id''`, but requiring identity only on the list -/
lemma List.map_id''' {f : α → α} {l : List α} (h : l.Forall fun x ↦ f x = x) :
    List.map f l = l := by
  induction l <;> simp_all

lemma List.map_congr {f g : α → β} {l : List α} (h : l.Forall fun x ↦ f x = g x) :
    List.map f l = List.map g l := by
  induction l <;> simp_all

lemma List.mapM_congr {f : α → m β} {g : α → m β} {l : List α}
    (e : ∀ x ∈ l, f x = g x) : List.mapM f l = List.mapM g l := by
  induction l <;> simp_all
