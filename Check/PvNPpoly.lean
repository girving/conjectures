import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Cases
import Check.List
import Small.PvNPpoly

/-!
### Spot checks on our `P/poly ≠ NP/poly` statement

1. We restate the conjecture in terms of sets of languages.
2. We show that the conjecture doesn't relativise when generalised to oracle circuits.
-/

open Classical
open Set
open Small
noncomputable section

variable {α β : Type}
variable {n m k s : ℕ}

/-!
### Rewrite `Circuit.size` in cleaner terms
-/

@[simp] lemma bmem_nil [DecidableEq α] (x : α) : bmem [] x = false := rfl

@[simp] lemma bmem_eq_true [DecidableEq α] (l : List α) (x : α) : bmem l x = true ↔ x ∈ l := by
  induction l with
  | nil => simp
  | cons y ys ih => simp [ih, bmem]

@[simp] lemma toFinset_binsert [DecidableEq α] (l : List α) (x : α) :
    (binsert l x).toFinset = insert x l.toFinset := by
  simp only [binsert, bmem_eq_true]
  split_ifs with m
  all_goals simp [m]

/-- `Finset`-version of `subs` -/
def Small.Circuit.fsubs (c : Circuit n) : Finset (Circuit n) := {c} ∪ match c with
  | .const _ => ∅
  | .leaf _ => ∅
  | .nand a b => a.fsubs ∪ b.fsubs

@[simp] lemma Small.Circuit.toFinset_subs (c : Circuit n) (s : List (Circuit n)) :
    (c.subs s).toFinset = c.fsubs ∪ s.toFinset := by
  induction c generalizing s <;> simp_all [subs, fsubs]

lemma Small.Circuit.dedup_subs (c : Circuit n) {s : List (Circuit n)} (d : s.Nodup) :
    (c.subs s).Nodup := by
  induction c generalizing s <;> aesop (add simp [subs, binsert, bmem_eq_true])

lemma Small.Circuit.size_eq (c : Circuit n) : c.size = c.fsubs.card := by
  have e := c.toFinset_subs []
  simp only [List.toFinset_nil, Finset.union_empty] at e
  rw [← e, List.card_toFinset, Circuit.size, (c.dedup_subs List.nodup_nil).dedup]

/-!
### Statement in terms of sets of languages
-/

/-- A language is a set of bitstrings for each size -/
def Lang : Type :=
  (n : ℕ) → Set (Fin n → Prop)

/-- `P/poly` is the set of languages with efficient decision procedures -/
def Ppoly : Set Lang :=
  {L | ∃ k : ℕ, ∀ n, ∃ c : Circuit n, c.size ≤ (n + 1) ^ k ∧ ∀ x, x ∈ L n ↔ c.eval x}

/-- `NP/poly` is the set of languages with efficient verifiers -/
def NPpoly : Set Lang :=
  {L | ∃ k : ℕ, ∀ n, ∃ c : Circuit (n + n), c.size ≤ (n + 1) ^ k ∧
    ∀ x, x ∈ L n ↔ ∃ y, c.eval (concat x y)}

/-- Pad a circuit with unused inputs -/
def Small.Circuit.pad (c : Circuit n) (m : ℕ) : Circuit (n + m) := match c with
  | .const b => .const b
  | .leaf i => .leaf ⟨i, by omega⟩
  | .nand a b => .nand (a.pad m) (b.pad m)

/-- Padding is injective -/
lemma Small.Circuit.injective_pad : (fun c : Circuit n ↦ c.pad m).Injective := by
  intro c d e
  match c, d with
  | .const _, .const _ => simp only [pad, const.injEq] at e; rw [e]
  | .leaf _, .leaf _ => apply congr_arg; simp only [pad, leaf.injEq, Fin.mk.injEq] at e; omega
  | .nand _ _, .nand _ _ =>
    simp only [pad, nand.injEq] at e
    rw [injective_pad e.1, injective_pad e.2]

/-- Padding respects subcircuits -/
@[simp] lemma Small.Circuit.fsubs_pad (c : Circuit n) :
    (c.pad m).fsubs = c.fsubs.map ⟨fun c ↦ c.pad m, injective_pad⟩ := by
  induction c <;> simp_all [fsubs, pad, Finset.map_union]

/-- Padding preserves size -/
@[simp] lemma Small.Circuit.size_pad (c : Circuit n) : (c.pad m).size = c.size := by
  simp only [size_eq, fsubs_pad, Finset.card_map]

/-- Padding preserves evaluation -/
@[simp] lemma Small.Circuit.eval_pad (c : Circuit n) (x : Fin n → Prop) (y : Fin m → Prop) :
    (c.pad m).eval (concat x y) = c.eval x := by
  induction c <;> simp_all [pad, eval, concat]

/-- One direction is easy -/
lemma Ppoly_subset_NPpoly : Ppoly ⊆ NPpoly := by
  intro L ⟨k, h⟩
  refine ⟨k, fun n ↦ ?_⟩
  obtain ⟨c, cs, m⟩ := h n
  exact ⟨c.pad n, by simpa, by simpa⟩

/-- Our quantifier-ish statement is equivalent to inequality of sets -/
theorem Ppoly_ne_NPpoly_iff_sets_ne : Ppoly_ne_NPpoly ↔ Ppoly ≠ NPpoly := by
  simp only [Ppoly_ne_NPpoly, ne_eq, subset_antisymm_iff, Ppoly_subset_NPpoly, true_and, not_subset]
  simp only [NPpoly, Ppoly, mem_setOf, not_exists]
  constructor
  · intro ⟨k, verify, ⟨size, fail⟩⟩
    refine ⟨fun n ↦ {x | ∃ y, (verify n).eval (concat x y)},
      ⟨k, fun n ↦ ⟨verify n, size n, by simp⟩⟩, fun p ↦ ?_⟩
    simp only [mem_setOf_eq, not_forall, not_exists, not_and]
    obtain ⟨n, fail⟩ := fail p
    refine ⟨n, fun search size ↦ ?_⟩
    specialize fail search size
    contrapose fail
    simpa [iff_comm (a := search.eval _)] using fail
  · intro ⟨L, ⟨k, good⟩, fail⟩
    refine ⟨k, fun n ↦ choose (good n), ?_, ?_⟩
    · intro n
      exact (choose_spec (good n)).1
    · intro p
      simp only [not_forall, not_exists, not_and] at fail
      obtain ⟨n, fail⟩ := fail p
      refine ⟨n, fun search size ↦ ?_⟩
      specialize fail search size
      replace good := (choose_spec (good n)).2
      contrapose fail
      simp only [eq_iff_iff, not_exists, Decidable.not_not] at fail ⊢
      intro x
      simp only [good x, ← fail x]

/-!
### Oracle-relative circuits: basics

We generalize `Circuit` and such to oracle circuits, then show that trivial oracles recover the
non-oracle `P/poly ≠ NP/poly` statement.
-/

/-- An oracle turns some bits into one -/
def Oracle : Type :=
  List Prop → Prop

variable {o : Oracle}

/-- An oracle-relative Boolean circuit on `n` bits -/
inductive OCircuit (n : ℕ) : Type where
  | const : Bool → OCircuit n
  | leaf : Fin n → OCircuit n
  | nand : OCircuit n → OCircuit n → OCircuit n
  | query : List (OCircuit n) → OCircuit n

/-- A total size function that decreases during induction -/
def OCircuit.well : OCircuit n → ℕ
  | .const _ => 0
  | .leaf _ => 0
  | .nand a b => 1 + a.well + b.well
  | .query qs => 1 + (qs.map well).sum

/-- Structural induction on oracle circuits -/
lemma OCircuit.induction {p : OCircuit n → Prop} (const : ∀ b, p (const b)) (leaf : ∀ i, p (leaf i))
    (query : ∀ qs, qs.Forall p → p (query qs)) (nand : ∀ a b, p a → p b → p (nand a b))
    (c : OCircuit n) : p c := match c with
  | .const b => const b
  | .leaf b => leaf b
  | .nand a b => by
    have aw : a.well < (OCircuit.nand a b).well := by simp only [well]; omega
    have bw : b.well < (OCircuit.nand a b).well := by simp only [well]; omega
    exact nand _ _ (induction const leaf query nand a) (induction const leaf query nand b)
  | .query qs => by
    have lt : qs.Forall (fun q ↦ q.well < (OCircuit.query qs).well) := by
      induction qs with
      | nil => simp only [List.Forall]
      | cons q qs h =>
        simp only [well, List.map_cons, List.sum_cons, List.forall_cons] at h ⊢
        exact ⟨by omega, h.imp fun s lt ↦ by omega⟩
    exact query _ (lt.imp fun s lt ↦ induction const leaf query nand s)
  termination_by c.well

/-- All subcircuits of an `OCircuit` -/
def OCircuit.subs (c : OCircuit n) : Finset (OCircuit n) := {c} ∪ match c with
  | .const _ => ∅
  | .leaf _ => ∅
  | .nand a b => a.subs ∪ b.subs
  | .query qs => qs.foldl (fun s q ↦ q.subs ∪ s) ∅

@[simp] lemma OCircuit.mem_subs (c : OCircuit n) : c ∈ c.subs := by unfold subs; simp

/-- Membership in a fold of `subs` unions -/
lemma OCircuit.mem_foldl_subs {qs : List (OCircuit n)} {init : Finset (OCircuit n)}
    {d : OCircuit n} :
    d ∈ qs.foldl (fun s q ↦ q.subs ∪ s) init ↔ (∃ q ∈ qs, d ∈ q.subs) ∨ d ∈ init := by
  induction qs generalizing init with
  | nil => simp
  | cons q qs h => simp only [List.foldl_cons, h, Finset.mem_union, List.mem_cons]; aesop

lemma OCircuit.subs_nand_left (a b : OCircuit n) : a.subs ⊆ (nand a b).subs := by
  intro t m
  unfold subs
  simp only [Finset.singleton_union, Finset.mem_insert, Finset.mem_union]
  exact .inr (.inl m)

lemma OCircuit.subs_nand_right (a b : OCircuit n) : b.subs ⊆ (nand a b).subs := by
  intro t m
  unfold subs
  simp only [Finset.singleton_union, Finset.mem_insert, Finset.mem_union]
  exact .inr (.inr m)

lemma OCircuit.subs_query {q : OCircuit n} {qs : List (OCircuit n)} (m : q ∈ qs) :
    q.subs ⊆ (query qs).subs := by
  intro t tm
  unfold subs
  simp only [Finset.singleton_union, Finset.mem_insert, mem_foldl_subs, Finset.notMem_empty,
    or_false]
  exact .inr ⟨q, m, tm⟩

@[simp] lemma OCircuit.mem_query_subs {q : OCircuit n} {qs : List (OCircuit n)} (m : q ∈ qs) :
    q ∈ (query qs).subs :=
  subs_query m (mem_subs q)

/-- Subcircuits have `well` at most the whole circuit's -/
lemma OCircuit.well_le_of_mem_subs {c d : OCircuit n} (m : d ∈ c.subs) : d.well ≤ c.well := by
  induction c using OCircuit.induction generalizing d with
  | const b => unfold subs at m; simp_all
  | leaf i => unfold subs at m; simp_all
  | nand a b ha hb =>
    unfold subs at m
    simp only [Finset.singleton_union, Finset.mem_insert, Finset.mem_union] at m
    rcases m with e | m | m
    · rw [e]
    · exact le_trans (ha m) (by simp only [well]; omega)
    · exact le_trans (hb m) (by simp only [well]; omega)
  | query qs h =>
    unfold subs at m
    simp only [Finset.singleton_union, Finset.mem_insert, mem_foldl_subs,
      Finset.notMem_empty, or_false] at m
    rcases m with e | ⟨q, qm, m⟩
    · rw [e]
    · simp only [List.forall_iff_forall_mem] at h
      have le1 := h q qm m
      have le2 : q.well ≤ (qs.map well).sum :=
        List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem qm)
      simp only [well]
      omega

/-- Anything inside a query's argument differs from the query -/
lemma OCircuit.ne_query_of_mem_subs {d q : OCircuit n} {qs : List (OCircuit n)} (qm : q ∈ qs)
    (sub : d ∈ q.subs) : d ≠ query qs := by
  have h1 := well_le_of_mem_subs sub
  have h2 : q.well ≤ (qs.map well).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem qm)
  intro e
  rw [e] at h1
  simp only [well] at h1
  omega

/-- We need to count the size of queries in oracle-relative gates to have a fair notion of size -/
def OCircuit.gate_size : OCircuit n → ℕ
  | .const _ => 1
  | .leaf _ => 1
  | .nand _ _ => 1
  | .query q => 1 + q.length

/-- Oracle-relative circuit size, accounting for query sizes -/
def OCircuit.size (c : OCircuit n) : ℕ :=
  c.subs.sum gate_size

/-- `gate_size` is at least 1 -/
lemma OCircuit.le_gate_size (c : OCircuit n) : 1 ≤ c.gate_size := by
  cases c <;> simp [gate_size]

/-- Evaluate a circuit on given bits -/
def OCircuit.eval (c : OCircuit n) (o : Oracle) (x : Fin n → Prop) : Prop := match c with
  | .const b => b
  | .leaf i => x i
  | .nand a b => ¬(a.eval o x ∧ b.eval o x)
  | .query qs => o (qs.map fun q ↦ q.eval o x)

/-- Lift a non-oracle circuit to an oracle circuit -/
def Small.Circuit.oracle : Circuit n → OCircuit n
  | .const b => .const b
  | .leaf i => .leaf i
  | .nand a b => .nand a.oracle b.oracle

/-- `oracle` is injective -/
lemma Small.Circuit.injective_oracle : (oracle (n := n)).Injective := by
  intro c d e
  match c, d with
  | .const _, .const _ => simp only [oracle, OCircuit.const.injEq] at e; rw [e]
  | .leaf _, .leaf _ => simp only [oracle, OCircuit.leaf.injEq] at e; rw [e]
  | .nand _ _, .nand _ _ =>
    simp only [oracle, OCircuit.nand.injEq] at e
    rw [injective_oracle e.1, injective_oracle e.2]

/-- `oracle` respects subcircuits -/
@[simp] lemma Small.Circuit.fsubs_oracle (c : Circuit n) :
    c.oracle.subs = c.fsubs.map ⟨fun c ↦ c.oracle, injective_oracle⟩ := by
  induction c <;> simp_all [fsubs, OCircuit.subs, oracle, Finset.map_union]

/-- `oracles` produces size-1 gates -/
@[simp] lemma Small.Circuit.gate_size_oracle (c : Circuit n) : c.oracle.gate_size = 1 := by
  induction c <;> simp only [oracle, OCircuit.gate_size]

/-- `.oracle` preserves size -/
@[simp] lemma Small.Circuit.size_oracle (c : Circuit n) : (c.oracle).size = c.size := by
  simp [size_eq, OCircuit.size]

/-- `.oracle`'s effect on evaluation -/
@[simp] lemma Small.Circuit.eval_oracle (c : Circuit n) {x : Fin n → Prop} :
    c.oracle.eval o x = c.eval x := by
  induction c <;> simp_all [oracle, eval, OCircuit.eval]

/-- Smash a trivial oracle into a circuit, replacing each `query` with `const` -/
def OCircuit.trivial (c : OCircuit n) (p : Prop) : Circuit n := match c with
  | .const b => .const b
  | .leaf i => .leaf i
  | .nand a b => .nand (a.trivial p) (b.trivial p)
  | .query _ => .const p

/-- `trivial` respects `subs` -/
lemma OCircuit.fsubs_trivial (c : OCircuit n) (p : Prop) :
    (c.trivial p).fsubs ⊆ c.subs.image (fun c ↦ c.trivial p) := by
  induction c using OCircuit.induction <;>
    simp_all [trivial, Circuit.fsubs, subs, Finset.image_union]; grind

/-- `.trivial` reduces size -/
lemma OCircuit.size_trivial_le (c : OCircuit n) (p : Prop) : (c.trivial p).size ≤ c.size := by
  simp only [size, Circuit.size_eq]
  refine le_trans (Finset.card_mono (fsubs_trivial _ _)) (le_trans Finset.card_image_le ?_)
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ ↦ OCircuit.le_gate_size _

/-- `.trivial`'s effect on evaluation -/
@[simp] lemma OCircuit.eval_trivial (c : OCircuit n) (p : Prop) (x : Fin n → Prop) :
    (c.trivial p).eval x = c.eval (fun _ ↦ p) x := by
  induction c using OCircuit.induction <;> simp_all [trivial, eval, Circuit.eval]

/-- Pad with unused inputs -/
def OCircuit.pad (c : OCircuit n) (m : ℕ) : OCircuit (n + m) := match c with
  | .const b => .const b
  | .leaf i => .leaf ⟨i, by omega⟩
  | .nand a b => .nand (a.pad m) (b.pad m)
  | .query qs => .query (qs.map fun c ↦ c.pad m)

/-- Left inverse to `pad` -/
def OCircuit.unpad (c : OCircuit (n + m)) : OCircuit n := match c with
  | .const b => .const b
  | .leaf i => if h : i < n then .leaf ⟨i, h⟩ else .const false
  | .nand a b => .nand (a.unpad) (b.unpad)
  | .query qs => .query (qs.map unpad)

/-- `unpad` is a left inverse to `pad` -/
lemma OCircuit.unpad_pad (c : OCircuit n) : (c.pad m).unpad = c := by
  induction c using OCircuit.induction <;> simp_all [unpad, pad, Function.comp_def, List.map_id''']

/-- Pad is injective -/
lemma OCircuit.injective_pad : (fun c : OCircuit n ↦ c.pad m).Injective :=
  Function.HasLeftInverse.injective ⟨unpad, unpad_pad⟩

/-- Padding respects subs -/
@[simp] lemma OCircuit.subs_pad (c : OCircuit n) :
    (c.pad m).subs = c.subs.map ⟨fun c ↦ c.pad m, injective_pad⟩ := by
  induction c using OCircuit.induction with
  | const b => simp_all [pad, subs]
  | leaf i => simp_all [pad, subs]
  | nand a b ha hb => simp_all [pad, subs, Finset.map_union]
  | query qs h =>
    simp_all only [pad, subs, List.foldl_map, Finset.singleton_union, Finset.map_insert,
      Function.Embedding.coeFn_mk]
    refine congr_arg₂ _ rfl ?_
    induction qs using List.reverseRecOn with
    | nil => simp
    | append_singleton qs q hq =>
      simp_all only [List.forall_append, List.Forall, List.foldl_append, List.foldl_cons,
        List.foldl_nil, Finset.map_union]

@[simp] lemma OCircuit.gate_size_pad (c : OCircuit n) : (c.pad m).gate_size = c.gate_size := by
  cases c <;> simp_all [gate_size, pad]

/-- Padding preserves size -/
@[simp] lemma OCircuit.size_pad (c : OCircuit n) : (c.pad m).size = c.size := by simp [size]

/-- Padding preserves evaluation -/
@[simp] lemma OCircuit.eval_pad (c : OCircuit n) (x : Fin n → Prop) (y : Fin m → Prop) :
    (c.pad m).eval o (concat x y) = c.eval o x := by
  induction c using OCircuit.induction with
  | const b => simp only [pad, eval, OCircuit.eval]
  | leaf i => simp only [pad, eval, concat, Fin.is_lt, ↓reduceDIte, Fin.eta]
  | nand a b ha hb => simp_all only [pad, eval]
  | query qs h => simp_all only [pad, eval, List.map_map, Function.comp_def, List.map_congr h]

/-- `P/poly` relative to an oracle `o` -/
def OPpoly (o : Oracle) : Set Lang :=
  {L | ∃ k : ℕ, ∀ n, ∃ c : OCircuit n, c.size ≤ (n + 1) ^ k ∧ ∀ x, x ∈ L n ↔ c.eval o x}

/-- `NP/poly` relative to an oracle `o` -/
def ONPpoly (o : Oracle) : Set Lang :=
  {L | ∃ k : ℕ, ∀ n, ∃ c : OCircuit (n + n), c.size ≤ (n + 1) ^ k ∧
    ∀ x, x ∈ L n ↔ ∃ y, c.eval o (concat x y)}

/-- Trivial oracles don't change `P/poly` -/
@[simp] lemma OPpoly_trivial {p : Prop} : OPpoly (fun _ ↦ p) = Ppoly := by
  ext L
  simp only [OPpoly, mem_setOf_eq, Ppoly]
  refine exists_congr fun k ↦ forall_congr' fun n ↦ ?_
  constructor
  · intro ⟨c, cs, m⟩
    exact ⟨c.trivial p, le_trans (OCircuit.size_trivial_le _ _) cs, by simpa⟩
  · intro ⟨c, cs, m⟩
    exact ⟨c.oracle, by simpa, fun x ↦ by simp [m]⟩

/-- Trivial oracles don't change `NP/poly` -/
@[simp] lemma ONPpoly_trivial {p : Prop} : ONPpoly (fun _ ↦ p) = NPpoly := by
  ext L
  simp only [ONPpoly, mem_setOf_eq, NPpoly]
  refine exists_congr fun k ↦ forall_congr' fun n ↦ ?_
  constructor
  · intro ⟨c, cs, m⟩
    exact ⟨c.trivial p, le_trans (OCircuit.size_trivial_le _ _) cs, by simpa⟩
  · intro ⟨c, cs, m⟩
    exact ⟨c.oracle, by simpa, fun x ↦ by simp [m]⟩

/-- One direction is still easy -/
lemma OPpoly_subset_ONPpoly (o : Oracle) : OPpoly o ⊆ ONPpoly o := by
  intro L ⟨k, h⟩
  refine ⟨k, fun n ↦ ?_⟩
  obtain ⟨c, cs, m⟩ := h n
  exact ⟨c.pad n, by simpa, by simpa⟩

/-!
### Encodings to and from bitstrings

In order to exhibit oracles that send `P/poly` vs `NP/poly` one way or the other, we need to encode
information into bitstrings. We make a typeclass for this purpose, and build up associated tools.
-/

/-- An encoding `α → List Prop` that is prefix-free: no codeword is a prefix of another -/
class Code (α : Type) : Type where
  /-- Encode a type into a bitstring -/
  enc : α → List Bool
  /-- Decode from the first part of a bitstring, returning the remaining bits -/
  dec : List Bool → Option (α × List Bool)
  /-- Encode → decode works, even with a suffix (this implies prefix-free) -/
  dec_enc (x : α) (c : List Bool) : dec (enc x ++ c) = some (x, c)

export Code (enc dec dec_enc)

/-- Bools are easy to code -/
instance : Code Bool where
  enc b := [b]
  dec c := match c with
    | [] => none
    | b :: c => some (b, c)
  dec_enc b c := by simp only [List.cons_append, List.nil_append]

/-- The naive Elias Gamma code for natural numbers, which is about twice as long as optimal -/
def Nat.eliasEnc (n : ℕ) : List Bool :=
  if n = 0 then [false] else true :: Odd n :: eliasEnc (n / 2)
def Nat.eliasDec : List Bool → Option (ℕ × List Bool)
  | [] => none
  | [true] => none
  | false :: c => some (0, c)
  | true :: b :: c => match Nat.eliasDec c with
    | none => none
    | some (n, c) => some (2 * n + if b then 1 else 0, c)
instance : Code Nat where
  enc := Nat.eliasEnc
  dec := Nat.eliasDec
  dec_enc n c := by
    induction' n using Nat.strong_induction_on with n h generalizing c
    unfold Nat.eliasEnc
    split_ifs with n0
    · simp only [List.cons_append, List.nil_append, Nat.eliasDec, n0]
    · have n2 : n / 2 < n := by omega
      simp [Nat.eliasDec, h _ n2, Nat.odd_iff]
      split_ifs <;> omega
lemma Nat.length_enc_le (n : ℕ) : (enc n).length ≤ 2 * n.log2 + 3 := by
  induction' n using Nat.strong_induction_on with n h
  simp only [enc] at h ⊢
  unfold eliasEnc
  split_ifs with n0
  · simp only [List.length_cons, List.length_nil, zero_add, n0, log2_zero, mul_zero, one_le_ofNat]
  · simp only [List.length_cons, add_le_add_iff_right]
    by_cases n1 : n = 1
    · simp only [n1, reduceDiv]
      decide +kernel
    · apply le_trans (h _ (by omega))
      nth_rw 2 [Nat.log2_def]
      grind

/-- Encoding of lists -/
def List.enc [Code α] (xs : List α) : List Bool :=
  Code.enc xs.length ++ xs.reverse.flatMap Code.enc
def List.dec [Code α] (c : List Bool) : Option (List α × List Bool) := do
  let (n, c) ← Code.dec (α := ℕ) c  -- Decode the length
  (List.range n).foldlM (init := ([], c)) (fun (xs,c) _ ↦ do
    let (x, c) ← Code.dec (α := α) c  -- Decode each element
    return (x :: xs, c))
instance [Code α] : Code (List α) where
  enc := List.enc
  dec := List.dec
  dec_enc xs c := by
    simp only [List.dec, List.enc, List.append_assoc, dec_enc, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    induction xs generalizing c with
    | nil => simp
    | cons x xs h => simp [List.range_succ, h, dec_enc]

/-- Encoding of tuples -/
instance [Code α] [Code β] : Code (α × β) where
  enc p := enc p.1 ++ enc p.2
  dec c := do
    let (x, c) ← dec c
    let (y, c) ← dec c
    return ((x, y), c)
  dec_enc p c := by simp [dec_enc]

/-- Encoding of dependent pairs -/
instance [Code α] {β : α → Type} [(x : α) → Code (β x)] : Code (Σ x, β x) where
  enc p := enc p.1 ++ enc p.2
  dec c := do
    let (x, c) ← dec c
    let (y, c) ← dec c
    return (⟨x, y⟩, c)
  dec_enc p c := by simp [dec_enc]

/-- Encoding of `Fin n` -/
instance : Code (Fin n) where
  enc k := enc k.val
  dec c := do let (k, c) ← dec (α := ℕ) c; if h : k < n then some (⟨k, h⟩, c) else none
  dec_enc k c := by simp [dec_enc k.val]

/-- `ℕ` but in unary to limit the value encodable in a small circuit -/
structure Unary : Type where n : ℕ
def Unary.dec : List Bool → Option (Unary × List Bool)
  | [] => none
  | true :: c => match dec c with
    | none => none
    | some (u, c) => some (⟨1 + u.n⟩, c)
  | false :: c => some (⟨0⟩, c)
instance : Code Unary where
  enc u := List.replicate u.n true ++ [false]
  dec := Unary.dec
  dec_enc u c := by
    induction' u with n
    induction' n with n h
    · simp [Unary.dec]
    · simp_all [Unary.dec, List.replicate_succ, add_comm _ n]

/-!
### Ordered subcircuits, for encoding purposes
-/

/-- All subcircuits of a circuit, in depth-first preorder -/
def OCircuit.dsubs (c : OCircuit n) (s : List (OCircuit n)) : List (OCircuit n) := match c with
  | .const _ => binsert s c
  | .leaf _ => binsert s c
  | .nand a b => binsert (a.dsubs (b.dsubs s)) c
  | .query qs => binsert (qs.foldl (fun s q ↦ q.dsubs s) s) c

/-- A list of circuits is closed is contains all subcircuits of its members, to the left -/
def Closed : List (OCircuit n) → Prop
  | [] => True
  | c :: s => Closed s ∧ ∀ d, d ≠ c → d ∈ c.subs → d ∈ s

@[simp] lemma OCircuit.toFinset_subs (c : OCircuit n) (s : List (OCircuit n)) :
    (c.dsubs s).toFinset = c.subs ∪ s.toFinset := by
  induction c using OCircuit.induction generalizing s with
  | const b => simp_all [subs, dsubs]
  | leaf i => simp_all [subs, dsubs]
  | nand a b ha hb => simp_all [subs, dsubs]
  | query qs h =>
    simp_all only [dsubs, toFinset_binsert, subs, Finset.singleton_union, Finset.insert_union]
    refine congr_arg₂ _ rfl ?_
    induction qs generalizing s with
    | nil => simp
    | cons q qs hq =>
      simp_all only [List.forall_cons, List.foldl_cons, ← Finset.union_assoc, Finset.union_empty,
        forall_const]
      generalize q.subs = t
      refine congr_arg₂ _ ?_ rfl
      clear h hq s q
      induction qs using List.reverseRecOn <;> simp_all

@[simp] lemma OCircuit.mem_dsubs (c : OCircuit n) {s : List (OCircuit n)} (d : OCircuit n) :
    d ∈ c.dsubs s ↔ d ∈ c.subs ∨ d ∈ s := by
  simp only [← List.mem_toFinset, toFinset_subs, Finset.mem_union]

lemma OCircuit.dedup_dsubs (c : OCircuit n) {s : List (OCircuit n)} (d : s.Nodup) :
    (c.dsubs s).Nodup := by
  induction c using OCircuit.induction generalizing s with
  | const b => aesop (add simp [dsubs, binsert, bmem_eq_true])
  | leaf i => aesop (add simp [dsubs, binsert, bmem_eq_true])
  | nand a b ha hb => aesop (add simp [dsubs, binsert, bmem_eq_true])
  | query qs h =>
    aesop (add simp [dsubs, binsert, bmem_eq_true])
      (add safe (by induction qs using List.reverseRecOn))

/-- `binsert` respects `Closed` -/
lemma Closed.binsert {s : List (OCircuit n)} {c : OCircuit n} (cl : Closed s)
    (sub : ∀ d, d ≠ c → d ∈ c.subs → d ∈ s) : Closed (binsert s c) := by
  unfold Small.binsert
  simp only [bmem_eq_true]
  split_ifs with m
  · exact cl
  · simp only [Closed, cl, true_and]
    exact sub

/-- Any suffix of `dsubs` is closed -/
lemma OCircuit.closed_dsubs (c : OCircuit n) {s : List (OCircuit n)} (cl : Closed s) :
    Closed (c.dsubs s) := by
  induction c using OCircuit.induction generalizing s with
  | const b => aesop (add simp [dsubs, subs]) (add safe apply [Closed.binsert])
  | leaf i => aesop (add simp [dsubs, subs]) (add safe apply [Closed.binsert])
  | nand a b => aesop (add simp [dsubs, subs]) (add safe apply [Closed.binsert])
  | query qs h =>
    simp only [dsubs]
    apply Closed.binsert
    · induction qs using List.reverseRecOn with
      | nil => simpa
      | append_singleton qs q hq =>
        simp only [List.forall_append, List.Forall] at h
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact h.2 (hq h.1)
    · intro d e m
      simp only [subs, Finset.singleton_union, Finset.mem_insert, e, false_or,
        ← List.mem_toFinset] at m ⊢
      refine Finset.mem_of_subset ?_ m
      clear m e d cl h
      induction qs using List.reverseRecOn with
      | nil => simp
      | append_singleton qs q hq =>
        simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, toFinset_subs] at hq ⊢
        exact Finset.union_subset_union_right hq

@[simp] lemma OCircuit.closed_dsubs_nil (c : OCircuit n) : Closed (c.dsubs []) :=
   c.closed_dsubs (s := []) (by simp only [Closed])

/-- Closed lists are closed under `subs` -/
lemma Closed.subs {s : List (OCircuit n)} (cl : Closed s) {c d : OCircuit n} (m : c ∈ s)
    (dc : d ∈ c.subs) : d ∈ s := by
  induction s with
  | nil => simp at m
  | cons e s h =>
    simp only [Closed, ne_eq] at cl
    by_cases de : d = e
    · simp only [de, List.mem_cons, true_or]
    · right
      rcases m with ce | m
      · exact cl.2 _ de (by assumption)
      · apply h cl.1 (by assumption)

/-- Suffixes are closd -/
lemma Closed.suffix {s t : List (OCircuit n)} (cl : Closed (t ++ s)) : Closed s := by
  induction t with
  | nil => exact cl
  | cons d t h => exact h cl.1

/-- Membership in a fold of `dsubs` -/
lemma OCircuit.mem_foldl_dsubs {qs s : List (OCircuit n)} {d : OCircuit n} :
    d ∈ qs.foldl (fun s q ↦ q.dsubs s) s ↔ (∃ q ∈ qs, d ∈ q.subs) ∨ d ∈ s := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs h => simp only [List.foldl_cons, h, mem_dsubs, List.mem_cons]; aesop

/-- `binsert` of something new prepends -/
lemma head?_binsert {s : List (OCircuit n)} {c : OCircuit n} (m : c ∉ s) :
    (binsert s c).head? = some c := by
  have b : bmem s c = false := by
    rw [← Bool.not_eq_true, bmem_eq_true]
    exact m
  simp only [binsert, b, Bool.false_eq_true, if_false, List.head?_cons]

@[simp] lemma OCircuit.head_dsubs_nil (c : OCircuit n) : (c.dsubs []).head? = some c := by
  cases c with
  | const b => simp [dsubs, binsert, bmem]
  | leaf i => simp [dsubs, binsert, bmem]
  | nand a b =>
    simp only [dsubs]
    refine head?_binsert fun m ↦ ?_
    simp only [mem_dsubs, List.not_mem_nil, or_false] at m
    rcases m with m | m
    all_goals { have le := well_le_of_mem_subs m; simp only [well] at le; omega }
  | query qs =>
    simp only [dsubs]
    refine head?_binsert fun m ↦ ?_
    simp only [mem_foldl_dsubs, List.not_mem_nil, or_false] at m
    obtain ⟨q, qm, m⟩ := m
    have le := le_trans (well_le_of_mem_subs m)
      (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem qm))
    simp only [well] at le
    omega

/-!
### Encodings of circuits
-/

/-- Gates referencing earlier gates, for encoding purposes -/
inductive OGate (n : ℕ) : Type where
  | const : Bool → OGate n
  | leaf : Fin n → OGate n
  | query : List ℕ → OGate n
  | nand : ℕ → ℕ → OGate n

/-- Encoding of gates -/
instance : Code (OGate n) where
  enc g := match g with
    | .const b => enc 0 ++ enc (decide b)
    | .leaf k => enc 1 ++ enc k
    | .query qs => enc 2 ++ enc qs
    | .nand a b => enc 3 ++ enc a ++ enc b
  dec c := do
    let (g, c) ← dec (α := ℕ) c
    match g with
    | 0 => let (b, c) ← dec (α := Bool) c; return (.const b, c)
    | 1 => let (k, c) ← dec (α := Fin n) c; return (.leaf k, c)
    | 2 => let (qs, c) ← dec (α := List Nat) c; return (.query qs, c)
    | 3 => let (a, c) ← dec (α := ℕ) c; let (b, c) ← dec (α := ℕ) c; return (.nand a b, c)
    | _ => none
  dec_enc g c := by cases g <;> simp [dec_enc]

/-- We index from the end of the `dsubs` list so that lower circuits have stable indices. -/
def OCircuit.idx (c : OCircuit n) (s : List (OCircuit n)) : ℕ := s.reverse.idxOf c

/-- Indexing doesn't change if we prepend -/
lemma OCircuit.idx_append {c : OCircuit n} {s t : List (OCircuit n)} (m : c ∈ s) :
    c.idx (t ++ s) = c.idx s := by
  simp only [idx, List.reverse_append, List.idxOf_append, List.mem_reverse, m, ↓reduceIte]

/-- Indexing doesn't change if we prepend -/
lemma OCircuit.idx_cons {c d : OCircuit n} {s : List (OCircuit n)} (m : c ∈ s) :
    c.idx (d :: s) = c.idx s := by
  simpa using idx_append m (t := [d])

/-- Toplevel gate of a circuit, w.r.t. a list of subcircuits -/
def OCircuit.gate (c : OCircuit n) (s : List (OCircuit n)) : OGate n := match c with
  | .const b => .const b
  | .leaf k => .leaf k
  | .nand a b => .nand (a.idx s) (b.idx s)
  | .query qs => .query (qs.map fun q ↦ q.idx s)

/-- Expand a gate back into a circuit -/
def OGate.circuit (g : OGate n) (s : List (OCircuit n)) : Option (OCircuit n) := do match g with
  | .const b => return .const b
  | .leaf k => return .leaf k
  | .nand a b => return .nand (← s.reverse[a]?) (← s.reverse[b]?)
  | .query qs => return .query (← qs.mapM fun i ↦ s.reverse[i]?)

/-- If a list of circuits is closed, prepending to it doesn't change circuit → gate conversion -/
lemma Closed.gate_prepend {c : OCircuit n} {s t : List (OCircuit n)} (cl : Closed s) (m : c ∈ s) :
    c.gate (t ++ s) = c.gate s := by
  induction c using OCircuit.induction generalizing s t with
  | const b => simp only [OCircuit.gate]
  | leaf i => simp only [OCircuit.gate]
  | nand a b ha hb =>
    simp only [OCircuit.gate]
    rw [OCircuit.idx_append, OCircuit.idx_append]
    all_goals exact cl.subs m (by simp [OCircuit.subs])
  | query qs h =>
    simp only [OCircuit.gate]
    refine congr_arg _ (List.map_congr ?_)
    simp only [List.forall_iff_forall_mem]
    intro q qm
    apply OCircuit.idx_append
    apply cl.subs m
    simp [OCircuit.subs]
    right
    clear m cl s t h
    induction qs using List.reverseRecOn with
    | nil => simp at qm
    | append_singleton qs p hq =>
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at qm
      rcases qm with qp | qm
      · simp [hq qp]
      · simp [qm]

/-- If a list of circuits is closed, prepending to it doesn't change circuit → gate conversion -/
lemma Closed.map_gate_prepend (s t : List (OCircuit n)) (cl : Closed s) :
    s.map (fun d ↦ d.gate (t ++ s)) = s.map (fun d ↦ d.gate s) := by
  induction s generalizing t with
  | nil => simp
  | cons d s h =>
    simp only [List.map_cons]
    apply congr_arg₂
    · rw [cl.gate_prepend (by simp)]
    · apply List.map_congr
      simp only [List.forall_iff_forall_mem]
      intro d m
      rw [List.append_cons, cl.1.gate_prepend m, ← List.singleton_append, cl.1.gate_prepend m]

/-- If a list of circuits is closed, prepending to it doesn't change circuit → gate conversion -/
lemma Closed.map_gate_cons {c : OCircuit n} {s : List (OCircuit n)} (cl : Closed s) :
    s.map (fun d ↦ d.gate (c :: s)) = s.map (fun d ↦ d.gate s) := by
  simpa using cl.map_gate_prepend _ [c]

@[simp] lemma OCircuit.left_ne_nand (a b : OCircuit n) : a ≠ a.nand b := by
  suffices h : a.well ≠ (a.nand b).well by contrapose h; rw [← h]
  simp only [well, ne_eq]
  omega

@[simp] lemma OCircuit.right_ne_nand (a b : OCircuit n) : b ≠ a.nand b := by
  suffices h : b.well ≠ (a.nand b).well by contrapose h; rw [← h]
  simp only [well, ne_eq]
  omega

@[simp] lemma OCircuit.ne_query {q : OCircuit n} {qs : List (OCircuit n)} (m : q ∈ qs) :
    q ≠ query qs :=
  ne_query_of_mem_subs m (mem_subs q)

lemma OCircuit.get_idx {c : OCircuit n} {s : List (OCircuit n)} (m : c ∈ s) :
    s.reverse[c.idx s]? = c := by
  rw [idx, List.getElem?_idxOf (by simpa)]

lemma Closed.circuit_gate {c : OCircuit n} {s : List (OCircuit n)} (cl : Closed (c :: s)) :
    (c.gate (c :: s)).circuit s = c := by
  simp only [Closed] at cl
  induction c using OCircuit.induction generalizing s with
  | const b => simp only [OGate.circuit, OCircuit.gate, Option.pure_def]
  | leaf i => simp only [OGate.circuit, OCircuit.gate, Option.pure_def]
  | nand a b ha hb =>
    simp only [OCircuit.gate, OGate.circuit]
    simp only [ne_eq, OCircuit.subs, Finset.singleton_union, Finset.mem_insert,
      Finset.mem_union] at cl
    have am := cl.2 a (by simp)
    have bm := cl.2 b (by simp)
    simp only [OCircuit.left_ne_nand, OCircuit.mem_subs, true_or, or_true, forall_const,
      OCircuit.right_ne_nand] at am bm
    rw [OCircuit.idx_cons am, OCircuit.idx_cons bm, a.get_idx am, b.get_idx bm]
    simp
  | query qs h =>
    simp only [OCircuit.gate, OGate.circuit, List.mapM_map, Function.comp_def]
    rw [List.mapM_congr (g := fun x ↦ pure x)]
    · simp only [List.mapM_pure (f := fun x ↦ x), pure_bind, List.map_id']
      rfl
    · intro q qm
      replace cl := cl.2 q (OCircuit.ne_query qm) (OCircuit.mem_query_subs qm)
      rw [OCircuit.idx_cons cl, q.get_idx cl]
      rfl

/-- Encoding of oracle-relative gates -/
def OCircuit.enc (c : OCircuit n) : List Bool :=
  let s := c.dsubs []
  Code.enc (s.map (fun c ↦ c.gate s))
def OCircuit.dec (b : List Bool) : Option (OCircuit n × List Bool) := do
  let (gs,b) ← Code.dec (α := List (OGate n)) b
  let s ← gs.foldrM (fun g s ↦ do return (← g.circuit s) :: s) []
  let c ← s.head?
  return (c, b)
instance : Code (OCircuit n) where
  enc := OCircuit.enc
  dec := OCircuit.dec
  dec_enc c b := by
    simp only [OCircuit.dec, OCircuit.enc, dec_enc, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
    have cl := c.closed_dsubs_nil
    have e : ∀ s t : List (OCircuit n), t ++ s = c.dsubs [] →
        List.foldrM (fun g s ↦ (g.circuit s).bind fun c ↦ some (c :: s)) []
        (List.map (fun d ↦ d.gate s) s) = some s := by
      intro s t st
      simp only [← st] at cl
      induction s generalizing t with
      | nil => simp
      | cons d s h =>
        specialize h (t ++ [d]) (by simpa)
        replace cl := cl.suffix
        simp only [List.map_cons, cl.1.map_gate_cons, List.foldrM_cons, Option.bind_eq_bind]
        rw [h]
        · simp only [Option.bind_some, cl.circuit_gate]
        · simp [st]
    specialize e (c.dsubs []) [] (by simp)
    simp only [e, Option.bind_some, OCircuit.head_dsubs_nil]


/-!
### Length bounds on encodings

In order to pass encoded circuits to oracles inside polynomial-size circuits, we bound the
lengths of our encodings.
-/

/-- A crude linear bound on Elias gamma code length -/
lemma Nat.length_enc_le' (k : ℕ) : (enc k).length ≤ 2 * k + 3 := by
  refine le_trans (Nat.length_enc_le k) ?_
  have h := Nat.log2_le_self k
  omega

@[simp] lemma Bool.length_enc (b : Bool) : (enc b).length = 1 := rfl

@[simp] lemma Unary.length_enc (u : Unary) : (enc u).length = u.n + 1 := by
  show (List.replicate u.n true ++ [false]).length = u.n + 1
  simp

lemma List.length_enc [Code α] (l : List α) :
    (Code.enc l).length =
      (Code.enc l.length).length + (l.map fun x ↦ (Code.enc x).length).sum := by
  show (List.enc l).length = _
  simp only [List.enc, List.length_append, List.length_flatMap, List.map_reverse,
    List.sum_reverse]

lemma Prod.length_enc [Code α] [Code β] (x : α × β) :
    (enc x).length = (enc x.1).length + (enc x.2).length := by
  show (enc x.1 ++ enc x.2).length = _
  simp

lemma Sigma.length_enc [Code α] {γ : α → Type} [(x : α) → Code (γ x)] (x : Σ y, γ y) :
    (enc x).length = (enc x.1).length + (enc x.2).length := by
  show (enc x.1 ++ enc x.2).length = _
  simp

/-- Encodings are injective (a consequence of exact decoding) -/
lemma Code.enc_injective [Code α] : Function.Injective (enc : α → List Bool) := by
  intro x y e
  have hx := dec_enc x []
  rw [e, dec_enc y []] at hx
  simpa using hx.symm

/-!
### Size bounds on subcircuits
-/

@[simp] lemma OCircuit.subs_const (b : Bool) : (const b : OCircuit n).subs = {const b} := by
  unfold subs; simp

@[simp] lemma OCircuit.subs_leaf (i : Fin n) : (leaf i : OCircuit n).subs = {leaf i} := by
  unfold subs; simp

/-- Subcircuits of subcircuits are subcircuits -/
lemma OCircuit.subs_subset_of_mem {c d : OCircuit n} (m : d ∈ c.subs) : d.subs ⊆ c.subs := by
  induction c using OCircuit.induction generalizing d with
  | const b => simp_all
  | leaf i => simp_all
  | nand a b ha hb =>
    unfold subs at m
    simp only [Finset.singleton_union, Finset.mem_insert, Finset.mem_union] at m
    rcases m with e | m | m
    · rw [e]
    · exact subset_trans (ha m) (subs_nand_left a b)
    · exact subset_trans (hb m) (subs_nand_right a b)
  | query qs h =>
    unfold subs at m
    simp only [Finset.singleton_union, Finset.mem_insert, mem_foldl_subs, Finset.notMem_empty,
      or_false] at m
    rcases m with e | ⟨q, qm, m⟩
    · rw [e]
    · simp only [List.forall_iff_forall_mem] at h
      exact subset_trans (h q qm m) (subs_query qm)

/-- Gates are at most whole-circuit size -/
lemma OCircuit.gate_size_le_size {c d : OCircuit n} (m : d ∈ c.subs) : d.gate_size ≤ c.size :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) m

/-- Subcircuits are at most whole-circuit size -/
lemma OCircuit.size_le_of_mem_subs {c d : OCircuit n} (m : d ∈ c.subs) : d.size ≤ c.size :=
  Finset.sum_le_sum_of_subset (subs_subset_of_mem m)

/-- There are at most `size` subcircuits -/
lemma OCircuit.card_subs_le_size (c : OCircuit n) : c.subs.card ≤ c.size := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun d _ ↦ le_gate_size d

/-- Indices of present circuits are within range -/
lemma OCircuit.idx_lt_length {c : OCircuit n} {s : List (OCircuit n)} (m : c ∈ s) :
    c.idx s < s.length := by
  rw [idx, ← List.length_reverse]
  exact List.idxOf_lt_length_of_mem (by simpa)

/-- `dsubs` lists at most `size` subcircuits -/
lemma OCircuit.length_dsubs_le_size (c : OCircuit n) : (c.dsubs []).length ≤ c.size := by
  have e : (c.dsubs []).length = c.subs.card := by
    rw [← List.toFinset_card_of_nodup (c.dedup_dsubs List.nodup_nil)]
    simp only [toFinset_subs, List.toFinset_nil, Finset.union_empty]
  rw [e]
  exact card_subs_le_size c

/-- Encodings of gates are boundable in terms of `gate_size` -/
lemma OCircuit.length_enc_gate_le {d : OCircuit n} {s : List (OCircuit n)} (cl : Closed s)
    (ds : d ∈ s) :
    (Code.enc (d.gate s)).length ≤ d.gate_size * (4 * s.length + 2 * n + 11) := by
  cases d with
  | const b =>
    show (Code.enc 0 ++ Code.enc (decide b)).length ≤ _
    simp only [List.length_append, gate_size, one_mul, Bool.length_enc]
    have h0 := Nat.length_enc_le' 0
    omega
  | leaf i =>
    show (Code.enc 1 ++ Code.enc i).length ≤ _
    simp only [List.length_append, gate_size, one_mul]
    have h1 := Nat.length_enc_le' 1
    have hi : (Code.enc i).length ≤ 2 * n + 1 := by
      show (Code.enc i.val).length ≤ 2 * n + 1
      have h := Nat.length_enc_le' i.val
      have lt := i.isLt
      omega
    omega
  | nand a b =>
    show (Code.enc 3 ++ Code.enc (a.idx s) ++ Code.enc (b.idx s)).length ≤ _
    simp only [List.length_append, gate_size, one_mul]
    have am : a ∈ s := cl.subs ds (subs_nand_left a b (mem_subs a))
    have bm : b ∈ s := cl.subs ds (subs_nand_right a b (mem_subs b))
    have h3 := Nat.length_enc_le' 3
    have ha := Nat.length_enc_le' (a.idx s)
    have hb := Nat.length_enc_le' (b.idx s)
    have la := idx_lt_length am
    have lb := idx_lt_length bm
    omega
  | query qs =>
    show (Code.enc 2 ++ Code.enc (qs.map fun q ↦ q.idx s)).length ≤ _
    simp only [List.length_append, gate_size]
    have h2 := Nat.length_enc_le' 2
    rw [List.length_enc]
    simp only [List.length_map, List.map_map, Function.comp_def]
    have hl := Nat.length_enc_le' qs.length
    have hsum : ((qs.map fun q ↦ (Code.enc (q.idx s)).length).sum) ≤
        qs.length * (2 * s.length + 1) := by
      have h := List.sum_le_card_nsmul (qs.map fun q ↦ (Code.enc (q.idx s)).length)
        (2 * s.length + 1) ?_
      · simpa using h
      intro x xm
      simp only [List.mem_map] at xm
      obtain ⟨q, qm, e⟩ := xm
      have qsm : q ∈ s := cl.subs ds (subs_query qm (mem_subs q))
      have hq := Nat.length_enc_le' (q.idx s)
      have lq := idx_lt_length qsm
      omega
    have e1 : qs.length * (2 * s.length + 1) + 2 * qs.length =
        qs.length * (2 * s.length + 3) := by ring
    have e2 : (1 + qs.length) * (4 * s.length + 2 * n + 11) =
        (4 * s.length + 2 * n + 11) + qs.length * (4 * s.length + 2 * n + 11) := by ring
    have mono : qs.length * (2 * s.length + 3) ≤ qs.length * (4 * s.length + 2 * n + 11) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

/-- Circuit encodings have length polynomial in size -/
lemma OCircuit.length_enc_le (c : OCircuit n) :
    (Code.enc c).length ≤ 5 * (c.size + n + 2) ^ 2 := by
  have cl : Closed (c.dsubs []) := c.closed_dsubs_nil
  show (Code.enc ((c.dsubs []).map fun d ↦ d.gate (c.dsubs []))).length ≤ _
  rw [List.length_enc]
  simp only [List.length_map, List.map_map, Function.comp_def]
  have hL := c.length_dsubs_le_size
  have hlen := Nat.length_enc_le' (c.dsubs []).length
  have hsum : ((c.dsubs []).map fun d ↦ (Code.enc (d.gate (c.dsubs []))).length).sum ≤
      c.size * (4 * (c.dsubs []).length + 2 * n + 11) := by
    refine le_trans (List.sum_le_sum fun d dm ↦ length_enc_gate_le cl dm) ?_
    rw [List.sum_map_mul_right]
    have e : ((c.dsubs []).map gate_size).sum = c.size := by
      rw [← List.sum_toFinset _ (c.dedup_dsubs List.nodup_nil)]
      simp only [toFinset_subs, List.toFinset_nil, Finset.union_empty]
      rfl
    rw [e]
  have grow : c.size * (4 * (c.dsubs []).length + 2 * n + 11) ≤
      c.size * (4 * c.size + 2 * n + 11) := Nat.mul_le_mul_left _ (by omega)
  have final : 2 * c.size + 3 + c.size * (4 * c.size + 2 * n + 11) ≤
      5 * (c.size + n + 2) ^ 2 := by
    have e : 5 * (c.size + n + 2) ^ 2 = (2 * c.size + 3 + c.size * (4 * c.size + 2 * n + 11))
        + (c.size ^ 2 + 8 * c.size * n + 5 * n ^ 2 + 7 * c.size + 20 * n + 17) := by ring
    omega
  omega

/-!
### An oracle such that `P/poly = NP/poly`

We build an oracle that is (over)complete for the polynomial hierarchy: each query decodes into a
level, an input length `m`, and a verifier circuit, and the bits after the decoded prefix are the
input string. The oracle answers whether the verifier accepts some witness, with the verifier's
own oracle calls answered at strictly smaller levels. Levels are encoded in unary and query gates
pay for their arity, so a circuit can only express levels smaller than its own size; this grounds
the recursion.
-/

/-- Decoded unary values are smaller than the bitstring length -/
lemma Unary.dec_lt {bs rest : List Bool} {u : Unary} (h : Unary.dec bs = some (u, rest)) :
    u.n < bs.length := by
  induction bs generalizing u rest with
  | nil => simp [Unary.dec] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [Unary.dec, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simp
    | true =>
      simp only [Unary.dec] at h
      cases hd : Unary.dec bs with
      | none => rw [hd] at h; simp at h
      | some uc =>
        obtain ⟨u', c'⟩ := uc
        rw [hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        have lt := ih hd
        rw [← h.1]
        simp only [List.length_cons]
        omega

/-- Successfully decoding a pair means the first component decodes from the full string -/
lemma Code.dec_prod_fst {β : Type} [Code α] [Code β] {bs rest : List Bool} {x : α × β}
    (h : dec (α := α × β) bs = some (x, rest)) :
    ∃ rest', dec (α := α) bs = some (x.1, rest') := by
  have h' : (dec (α := α) bs).bind
      (fun p ↦ (dec (α := β) p.2).bind fun q ↦ some ((p.1, q.1), q.2)) = some (x, rest) := h
  cases hd : dec (α := α) bs with
  | none => rw [hd] at h'; simp at h'
  | some p =>
    rw [hd] at h'
    simp only [Option.bind_some] at h'
    cases he : dec (α := β) p.2 with
    | none => rw [he] at h'; simp at h'
    | some q =>
      rw [he] at h'
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h'
      refine ⟨p.2, ?_⟩
      have e : p.1 = x.1 := congrArg Prod.fst h'.1
      rw [← e]

set_option linter.unusedVariables false in
/-- An oracle that is (over)complete for the polynomial hierarchy -/
def powerful (level : ℕ∞ := ⊤) : Oracle := fun ps ↦
  match dec (α := Unary × Σ m : ℕ, OCircuit (m + m)) (ps.map fun p ↦ decide p) with
  | none => False
  | some ((⟨k⟩, ⟨m, c⟩), rest) =>
    if lk : level ≤ (k : ℕ∞) then False else
    ∃ y : Fin m → Prop, c.eval (powerful k) (concat (fun i ↦ rest.getD i false = true) y)
  termination_by level
  decreasing_by simp only [not_le] at lk; exact lk

/-- `powerful` answers a query identically at any level above the query's length -/
lemma powerful_congr {l₀ l₁ : ℕ∞} (ps : List Prop)
    (h0 : (ps.length : ℕ∞) ≤ l₀) (h1 : (ps.length : ℕ∞) ≤ l₁) :
    powerful l₀ ps = powerful l₁ ps := by
  rw [powerful]
  conv_rhs => rw [powerful]
  cases hd : dec (α := Unary × Σ m : ℕ, OCircuit (m + m)) (ps.map fun p ↦ decide p) with
  | none => rfl
  | some xr =>
    obtain ⟨⟨⟨k⟩, ⟨m, c⟩⟩, rest⟩ := xr
    obtain ⟨rest', hfst⟩ := Code.dec_prod_fst hd
    have klt : k < ps.length := by
      have h := Unary.dec_lt (u := ⟨k⟩) hfst
      simpa using h
    have k0 : ¬(l₀ ≤ (k : ℕ∞)) := by
      rw [not_le]
      exact lt_of_lt_of_le (by exact_mod_cast klt) h0
    have k1 : ¬(l₁ ≤ (k : ℕ∞)) := by
      rw [not_le]
      exact lt_of_lt_of_le (by exact_mod_cast klt) h1
    simp only [k0, k1, dif_neg, not_false_iff]

/-- Evaluation does not depend on the level, if the level is at least the circuit size -/
lemma OCircuit.eval_powerful_congr {c : OCircuit m} {x : Fin m → Prop} {l₀ l₁ : ℕ∞}
    (h0 : (c.size : ℕ∞) ≤ l₀) (h1 : (c.size : ℕ∞) ≤ l₁) :
    c.eval (powerful l₀) x = c.eval (powerful l₁) x := by
  revert h0 h1
  induction c using OCircuit.induction with
  | const b => intro _ _; simp only [eval]
  | leaf i => intro _ _; simp only [eval]
  | nand a b ha hb =>
    intro h0 h1
    have as : a.size ≤ (a.nand b).size := size_le_of_mem_subs (subs_nand_left a b (mem_subs a))
    have bs : b.size ≤ (a.nand b).size := size_le_of_mem_subs (subs_nand_right a b (mem_subs b))
    have as' : ((a.size : ℕ) : ℕ∞) ≤ ((a.nand b).size : ℕ∞) := by exact_mod_cast as
    have bs' : ((b.size : ℕ) : ℕ∞) ≤ ((a.nand b).size : ℕ∞) := by exact_mod_cast bs
    simp only [eval]
    rw [ha (le_trans as' h0) (le_trans as' h1), hb (le_trans bs' h0) (le_trans bs' h1)]
  | query qs h =>
    intro h0 h1
    simp only [eval]
    have e : (qs.map fun q ↦ q.eval (powerful l₀) x) = qs.map fun q ↦ q.eval (powerful l₁) x := by
      refine List.map_congr ?_
      rw [List.forall_iff_forall_mem]
      intro q qm
      have qsz : q.size ≤ (query qs).size := size_le_of_mem_subs (subs_query qm (mem_subs q))
      have qsz' : ((q.size : ℕ) : ℕ∞) ≤ ((query qs).size : ℕ∞) := by exact_mod_cast qsz
      exact (List.forall_iff_forall_mem.mp h) q qm (le_trans qsz' h0) (le_trans qsz' h1)
    rw [e]
    have lsz : qs.length + 1 ≤ (query qs).size := by
      have h := gate_size_le_size (mem_subs (query qs))
      simp only [gate_size] at h
      omega
    have lsz' : ((qs.map fun q ↦ q.eval (powerful l₁) x).length : ℕ∞) ≤
        ((query qs).size : ℕ∞) := by
      simp only [List.length_map]
      exact_mod_cast by omega
    exact powerful_congr _ (le_trans lsz' h0) (le_trans lsz' h1)

@[simp] lemma OCircuit.size_const (b : Bool) : (const b : OCircuit n).size = 1 := by
  simp [size, gate_size]

/-- Reduce an application of `powerful` given a successful query decode -/
lemma powerful_some {l : ℕ∞} {ps : List Prop} {u mi : ℕ} {c : OCircuit (mi + mi)}
    {rest : List Bool}
    (hd : dec (α := Unary × Σ m : ℕ, OCircuit (m + m)) (ps.map fun p ↦ decide p) =
      some ((⟨u⟩, ⟨mi, c⟩), rest)) :
    powerful l ps = if l ≤ (u : ℕ∞) then False else
      ∃ y : Fin mi → Prop, c.eval (powerful u) (concat (fun i ↦ rest.getD i false = true) y) := by
  rw [powerful, hd]
  rfl

/-- Query the powerful oracle once, passing a verifier circuit and our input bits -/
def powerfulQuery (v : OCircuit (n + n)) : OCircuit n :=
  .query ((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).map .const
    ++ (List.finRange n).map .leaf)

/-- Reading an input bit back out of the bits we pass to the oracle -/
lemma getD_map_finRange {f : Fin n → Bool} {i : Fin n} :
    ((List.finRange n).map f).getD i false = f i := by
  have hi : (i : ℕ) < ((List.finRange n).map f).length := by
    simp
  rw [List.getD_eq_getElem _ _ hi]
  simp

/-- `powerfulQuery` behaves as intended -/
lemma eval_powerfulQuery (v : OCircuit (n + n)) (x : Fin n → Prop) :
    (powerfulQuery v).eval (powerful ⊤) x = ∃ y, v.eval (powerful ⊤) (concat x y) := by
  have ep : (((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).map
      OCircuit.const ++ (List.finRange n).map OCircuit.leaf).map
        (fun q : OCircuit n ↦ q.eval (powerful ⊤) x)).map (fun p ↦ decide p) =
      Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m)) ++
        (List.finRange n).map (fun i ↦ decide (x i)) := by
    simp only [List.map_append, List.map_map, Function.comp_def, OCircuit.eval, Bool.decide_coe,
      List.map_id']
  have hd : dec (α := Unary × Σ m : ℕ, OCircuit (m + m))
      ((((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).map
      OCircuit.const ++ (List.finRange n).map OCircuit.leaf).map
        (fun q : OCircuit n ↦ q.eval (powerful ⊤) x)).map fun p ↦ decide p) =
      some ((⟨v.size⟩, ⟨n, v⟩), (List.finRange n).map fun i ↦ decide (x i)) := by
    rw [ep]
    exact dec_enc _ _
  simp only [powerfulQuery, OCircuit.eval]
  rw [powerful_some hd, if_neg (by simp)]
  have xe : (fun i : Fin n ↦ ((List.finRange n).map fun j ↦ decide (x j)).getD i false = true)
      = x := by
    funext i
    apply propext
    rw [getD_map_finRange]
    simp
  rw [xe]
  have ev : ∀ y, v.eval (powerful v.size) (concat x y) = v.eval (powerful ⊤) (concat x y) :=
    fun y ↦ OCircuit.eval_powerful_congr le_rfl le_top
  simp only [ev]

/-- The size of a query of atomic circuits -/
lemma OCircuit.size_query_le (qs : List (OCircuit n))
    (h : ∀ q ∈ qs, q.subs = {q} ∧ q.gate_size = 1) :
    (query qs).size ≤ 1 + qs.length + qs.toFinset.card := by
  have sub : (query qs).subs ⊆ insert (query qs) qs.toFinset := by
    intro d dm
    unfold subs at dm
    simp only [Finset.singleton_union, Finset.mem_insert, mem_foldl_subs, Finset.notMem_empty,
      or_false] at dm
    simp only [Finset.mem_insert, List.mem_toFinset]
    rcases dm with e | ⟨q, qm, dm⟩
    · exact .inl e
    · rw [(h q qm).1, Finset.mem_singleton] at dm
      exact .inr (dm ▸ qm)
  refine le_trans (Finset.sum_le_sum_of_subset sub) ?_
  have nm : query qs ∉ qs.toFinset := by
    simp only [List.mem_toFinset]
    intro m
    exact ne_query m rfl
  rw [Finset.sum_insert nm]
  have hs : ∑ d ∈ qs.toFinset, d.gate_size = qs.toFinset.card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun d dm ↦ ?_
    rw [List.mem_toFinset] at dm
    exact (h d dm).2
  rw [hs]
  simp only [gate_size]
  omega

/-- `powerfulQuery` circuits are small -/
lemma size_powerfulQuery_le (v : OCircuit (n + n)) :
    (powerfulQuery v).size ≤ v.size + 5 * (v.size + 2 * n + 2) ^ 2 + 4 * n + 7 := by
  refine le_trans (OCircuit.size_query_le _ ?_) ?_
  · intro q qm
    simp only [List.mem_append, List.mem_map] at qm
    rcases qm with ⟨b, _, e⟩ | ⟨i, _, e⟩
    · rw [← e]; exact ⟨OCircuit.subs_const b, rfl⟩
    · rw [← e]; exact ⟨OCircuit.subs_leaf i, rfl⟩
  · have hlen : ((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).map
        (OCircuit.const (n := n)) ++ (List.finRange n).map (OCircuit.leaf (n := n))).length =
        (Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).length + n := by
      simp
    have henc : (Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).length ≤
        (v.size + 1) + (2 * n + 3) + 5 * (v.size + 2 * n + 2) ^ 2 := by
      rw [Prod.length_enc, Sigma.length_enc]
      have h1 : (Code.enc (⟨v.size⟩ : Unary)).length = v.size + 1 := Unary.length_enc _
      have h2 : (Code.enc n).length ≤ 2 * n + 3 := Nat.length_enc_le' n
      have h3 : (Code.enc v).length ≤ 5 * (v.size + (n + n) + 2) ^ 2 := v.length_enc_le
      have e : v.size + (n + n) + 2 = v.size + 2 * n + 2 := by ring
      rw [e] at h3
      simp only []
      omega
    have hcard : ((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ, OCircuit (m + m))).map
        (OCircuit.const (n := n)) ++
        (List.finRange n).map (OCircuit.leaf (n := n))).toFinset.card ≤ n + 2 := by
      rw [List.toFinset_append]
      refine le_trans (Finset.card_union_le _ _) ?_
      have hc : ((Code.enc ((⟨v.size⟩, ⟨n, v⟩) : Unary × Σ m : ℕ,
          OCircuit (m + m))).map (OCircuit.const (n := n))).toFinset ⊆
          {OCircuit.const true, OCircuit.const false} := by
        intro d dm
        simp only [List.mem_toFinset, List.mem_map] at dm
        obtain ⟨b, _, e⟩ := dm
        cases b
        · simp [← e]
        · simp [← e]
      have hl := List.toFinset_card_le ((List.finRange n).map (OCircuit.leaf (n := n)))
      simp only [List.length_map, List.length_finRange] at hl
      have hc2 := Finset.card_le_card hc
      have : ({OCircuit.const true, OCircuit.const false} : Finset (OCircuit n)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    rw [hlen]
    omega

/-- `powerfulQuery` circuits are polynomially small -/
lemma size_powerfulQuery_poly {p : ℕ} (v : OCircuit (n + n)) (n1 : 1 ≤ n)
    (vs : v.size ≤ (n + 1) ^ p) : (powerfulQuery v).size ≤ (n + 1) ^ (2 * p + 8) := by
  refine le_trans (size_powerfulQuery_le v) ?_
  have a1 : 1 ≤ (n + 1) ^ p := Nat.one_le_pow _ _ (by omega)
  have b1 : n + 1 ≤ (n + 1) ^ (p + 1) := Nat.le_self_pow (by omega) _
  have ab : (n + 1) ^ p ≤ (n + 1) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsum : v.size + 2 * n + 2 ≤ 3 * (n + 1) ^ (p + 1) := by omega
  have hsq : (v.size + 2 * n + 2) ^ 2 ≤ 9 * ((n + 1) ^ (p + 1)) ^ 2 := by
    calc (v.size + 2 * n + 2) ^ 2 ≤ (3 * (n + 1) ^ (p + 1)) ^ 2 :=
          Nat.pow_le_pow_left hsum 2
      _ = 9 * ((n + 1) ^ (p + 1)) ^ 2 := by ring
  have hbig : 64 * ((n + 1) ^ (p + 1)) ^ 2 ≤ (n + 1) ^ (2 * p + 8) := by
    have h2 : 2 ≤ n + 1 := by omega
    have h64 : 64 ≤ (n + 1) ^ 6 := by
      calc (64 : ℕ) = 2 ^ 6 := by norm_num
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left h2 6
    calc 64 * ((n + 1) ^ (p + 1)) ^ 2 ≤ (n + 1) ^ 6 * ((n + 1) ^ (p + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ h64
      _ = (n + 1) ^ (2 * p + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hb2 : (n + 1) ^ (p + 1) ≤ ((n + 1) ^ (p + 1)) ^ 2 :=
    Nat.le_self_pow (by omega) _
  omega

/-- Relative to the `powerful` oracle, `P/poly = NP/poly` -/
theorem OPpoly_powerful : OPpoly (powerful ⊤) = ONPpoly (powerful ⊤) := by
  refine subset_antisymm (OPpoly_subset_ONPpoly _) fun L hL ↦ ?_
  obtain ⟨p, hv⟩ := hL
  refine ⟨2 * p + 8, fun n ↦ ?_⟩
  obtain ⟨v, vs, ve⟩ := hv n
  rcases Nat.eq_zero_or_pos n with rfl | n1
  · refine ⟨.const (decide ((fun i : Fin 0 ↦ i.elim0) ∈ L 0)), by simp, fun x ↦ ?_⟩
    have e : x = fun i : Fin 0 ↦ i.elim0 := funext fun i ↦ i.elim0
    simp only [OCircuit.eval, e, decide_eq_true_eq]
  · exact ⟨powerfulQuery v, size_powerfulQuery_poly v n1 vs,
      fun x ↦ by rw [eval_powerfulQuery]; exact ve x⟩

/-!
### An oracle such that `P/poly ≠ NP/poly`

We hide witnesses in the oracle: for a hidden set of inputs `x` with hidden witnesses `w x`, the
oracle accepts exactly the strings `bits x ++ bits (w x)`. A verifier can recognize `x` by
guessing the witness, so the induced language is in `NP/poly` relative to the oracle. Conversely,
a small circuit family can only discover few witnesses: the witnesses it discovers are
reconstructible from the set of "first discovery" locations, so a counting argument shows that
some hidden configuration defeats all small circuits at once. Choosing such configurations at a
sparse sequence of scales gives an oracle whose language is in `NP/poly` but not `P/poly`.
-/

/-- Build an oracle from a predicate on bitstrings -/
def Oracle.ofBool (F : List Bool → Prop) : Oracle := fun ps ↦ F (ps.map fun p ↦ decide p)

/-- Interpret booleans as an input to a circuit -/
def embed (x : Fin n → Bool) : Fin n → Prop := fun i ↦ x i = true

/-- The bitstring of a boolean input -/
def bits (x : Fin n → Bool) : List Bool := (List.finRange n).map x

@[simp] lemma length_bits (x : Fin n → Bool) : (bits x).length = n := by simp [bits]

lemma bits_injective : Function.Injective (bits (n := n)) := by
  intro x y e
  funext i
  have h := congrArg (fun l ↦ l.getD i false) e
  simpa only [bits, getD_map_finRange] using h

/-- Recover the first half of a concatenated bitstring -/
def uOf (pt : List Bool) : Fin n → Bool := fun i ↦ pt.getD i false

@[simp] lemma uOf_bits_append {u v : Fin n → Bool} : uOf (bits u ++ bits v) = u := by
  funext i
  simp only [uOf, List.getD]
  rw [List.getElem?_append_left (by simp)]
  have h := getD_map_finRange (f := u) (i := i)
  simpa only [bits, List.getD] using h

/-- Split a concatenated bitstring -/
lemma bits_append_inj {u v u' v' : Fin n → Bool}
    (e : bits u ++ bits v = bits u' ++ bits v') : u = u' ∧ v = v' := by
  have h := List.append_inj e (by simp)
  exact ⟨bits_injective h.1, bits_injective h.2⟩

/-- Evaluations agree for oracles that agree on all arising query patterns -/
lemma OCircuit.eval_congr_oracle {c : OCircuit n} {F G : List Bool → Prop} {xp : Fin n → Prop}
    (h : ∀ qs, OCircuit.query qs ∈ c.subs →
      (F (qs.map fun q ↦ decide (q.eval (Oracle.ofBool G) xp)) ↔
       G (qs.map fun q ↦ decide (q.eval (Oracle.ofBool G) xp)))) :
    c.eval (Oracle.ofBool F) xp = c.eval (Oracle.ofBool G) xp := by
  induction c using OCircuit.induction with
  | const b => simp only [eval]
  | leaf i => simp only [eval]
  | nand a b ha hb =>
    simp only [eval]
    rw [ha (fun qs m ↦ h qs (subs_nand_left a b m)),
        hb (fun qs m ↦ h qs (subs_nand_right a b m))]
  | query qs hq =>
    have e : ∀ q ∈ qs, q.eval (Oracle.ofBool F) xp = q.eval (Oracle.ofBool G) xp := by
      intro q qm
      exact (List.forall_iff_forall_mem.mp hq) q qm (fun qs' m ↦ h qs' (subs_query qm m))
    simp only [eval, Oracle.ofBool, List.map_map, Function.comp_def]
    have e2 : (qs.map fun q ↦ decide (q.eval (Oracle.ofBool F) xp)) =
        qs.map fun q ↦ decide (q.eval (Oracle.ofBool G) xp) :=
      List.map_congr_left fun q qm ↦ decide_eq_decide.mpr (iff_of_eq (e q qm))
    rw [e2]
    exact propext (h qs (mem_subs _))

/-- In a closed duplicate-free list, subcircuits appear strictly later -/
lemma Closed.idxOf_lt {l : List (OCircuit n)} (cl : Closed l) (nd : l.Nodup) {d d' : OCircuit n}
    (dm : d ∈ l) (sub : d' ∈ d.subs) (ne : d' ≠ d) (d'm : d' ∈ l) :
    l.idxOf d < l.idxOf d' := by
  induction l with
  | nil => simp at dm
  | cons e rest ih =>
    rcases List.mem_cons.mp dm with rfl | dm'
    · rw [List.idxOf_cons_self]
      have ne' : d' ≠ d := ne
      rw [List.idxOf_cons_ne _ (fun h ↦ ne' h.symm)]
      omega
    · have nde : (e ∉ rest) ∧ rest.Nodup := List.nodup_cons.mp nd
      have dne : d ≠ e := by rintro rfl; exact nde.1 dm'
      have d'rest : d' ∈ rest := cl.1.subs dm' sub
      have d'ne : d' ≠ e := by rintro rfl; exact nde.1 d'rest
      rw [List.idxOf_cons_ne _ (fun h ↦ dne h.symm),
        List.idxOf_cons_ne _ (fun h ↦ d'ne h.symm)]
      exact Nat.succ_lt_succ (ih cl.1 nde.2 dm' d'rest)

/-- `2^k` is at most `2 * k!` -/
lemma Nat.two_pow_le_two_mul_factorial : ∀ k : ℕ, 2 ^ k ≤ 2 * k.factorial
  | 0 => by simp
  | 1 => by simp [Nat.factorial]
  | (k + 2) => by
    calc 2 ^ (k + 2) = 2 ^ (k + 1) * 2 := by ring
      _ ≤ 2 * (k + 1).factorial * 2 :=
          Nat.mul_le_mul_right _ (two_pow_le_two_mul_factorial (k + 1))
      _ ≤ 2 * ((k + 2) * (k + 1).factorial) := by rw [Nat.factorial_succ] at *; ring_nf; omega
      _ = 2 * (k + 2).factorial := by simp [Nat.factorial_succ]

/-- Partial geometric sums of powers of two -/
lemma Nat.sum_two_pow_lt (N : ℕ) : ∑ k ∈ Finset.range N, 2 ^ k < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- A weak, crude form of `(1 + 1/m)^m ≤ e` -/
lemma Nat.add_one_pow_le_four_mul (m : ℕ) : (m + 1) ^ m ≤ 4 * m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | m1
  · simp
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.two_pow_pos m)
  have expand : (m + 1) ^ m = ∑ k ∈ Finset.range (m + 1), m ^ k * m.choose k := by
    simpa using add_pow m 1 m
  have key : ∀ k ∈ Finset.range (m + 1), 2 ^ m * (m ^ k * m.choose k) ≤ 2 ^ k * (2 * m ^ m) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have km : k ≤ m := by omega
    have e2 : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
      rw [← pow_add]
      congr 1
      omega
    rw [e2, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have h2 : (m - k).factorial * m.choose k ≤ m ^ (m - k) := by
      rw [← Nat.choose_symm km, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _
    calc 2 ^ (m - k) * (m ^ k * m.choose k)
        ≤ 2 * (m - k).factorial * (m ^ k * m.choose k) :=
          Nat.mul_le_mul_right _ (Nat.two_pow_le_two_mul_factorial _)
      _ = 2 * (m ^ k * ((m - k).factorial * m.choose k)) := by ring
      _ ≤ 2 * (m ^ k * m ^ (m - k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
      _ = 2 * m ^ m := by rw [← pow_add, Nat.add_sub_cancel' km]
  calc 2 ^ m * (m + 1) ^ m
      = ∑ k ∈ Finset.range (m + 1), 2 ^ m * (m ^ k * m.choose k) := by
        rw [expand, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (m + 1), 2 ^ k * (2 * m ^ m) := Finset.sum_le_sum key
    _ = (∑ k ∈ Finset.range (m + 1), 2 ^ k) * (2 * m ^ m) := by rw [← Finset.sum_mul]
    _ ≤ 2 ^ (m + 1) * (2 * m ^ m) := Nat.mul_le_mul_right _ (Nat.sum_two_pow_lt (m + 1)).le
    _ = 2 ^ m * (4 * m ^ m) := by ring

/-- A hidden configuration: a membership bit and a witness for each input -/
def Config (n : ℕ) : Type := ((Fin n → Bool) → Bool) × ((Fin n → Bool) → (Fin n → Bool))

instance : Fintype (Config n) := by unfold Config; infer_instance

/-- A background oracle, overlaid with the strings of a configuration at length `n + n` -/
def overlay (bg : List Bool → Prop) (θ : Config n) : List Bool → Prop := fun l ↦
  if l.length = n + n then ∃ u, θ.1 u = true ∧ l = bits u ++ bits (θ.2 u) else bg l

/-- A circuit decides a configuration if it computes the membership bits -/
def Decides (bg : List Bool → Prop) (c : OCircuit n) (θ : Config n) : Prop :=
  ∀ x : Fin n → Bool, c.eval (Oracle.ofBool (overlay bg θ)) (embed x) ↔ θ.1 x = true

/-- A background oracle, overlaid with discovered pins at length `n + n` -/
def pinsOverlay (bg : List Bool → Prop) (P : (Fin n → Bool) → Option (Fin n → Bool)) :
    List Bool → Prop := fun l ↦
  if l.length = n + n then ∃ u v, P u = some v ∧ l = bits u ++ bits v else bg l

/-- All inputs, in a fixed order -/
def inputs (n : ℕ) : List (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).toList

@[simp] lemma mem_inputs (x : Fin n → Bool) : x ∈ inputs n := by simp [inputs]

@[simp] lemma length_inputs : (inputs n).length = 2 ^ n := by
  simp [inputs, Finset.length_toList]

/-- All subcircuits, children before parents -/
def glist (c : OCircuit n) : List (OCircuit n) := (c.dsubs []).reverse

lemma nodup_glist (c : OCircuit n) : (glist c).Nodup :=
  List.nodup_reverse.mpr (c.dedup_dsubs List.nodup_nil)

@[simp] lemma mem_glist {c d : OCircuit n} : d ∈ glist c ↔ d ∈ c.subs := by
  rw [glist, List.mem_reverse, ← List.mem_toFinset]
  simp only [OCircuit.toFinset_subs, List.toFinset_nil, Finset.union_empty]

lemma length_glist_le (c : OCircuit n) : (glist c).length ≤ c.size := by
  rw [glist, List.length_reverse]
  exact c.length_dsubs_le_size

lemma length_glist_pos (c : OCircuit n) : 0 < (glist c).length := by
  rw [List.length_pos_iff]
  intro h
  have m : c ∈ glist c := mem_glist.mpr (OCircuit.mem_subs c)
  rw [h] at m
  simp at m

/-- The index of a gate, children first -/
def gIdx (c d : OCircuit n) : ℕ := (glist c).length - 1 - (c.dsubs []).idxOf d

lemma gIdx_lt {c d : OCircuit n} (_ : d ∈ c.subs) : gIdx c d < (glist c).length := by
  have h := length_glist_pos c
  simp only [gIdx]
  omega

lemma getD_gIdx {c d : OCircuit n} (m : d ∈ c.subs) :
    (glist c).getD (gIdx c d) (.const false) = d := by
  have dm : d ∈ c.dsubs [] := by
    rw [← List.mem_reverse]
    exact mem_glist.mpr m
  have il : (c.dsubs []).idxOf d < (c.dsubs []).length := List.idxOf_lt_length_of_mem dm
  have gl := gIdx_lt m
  rw [List.getD_eq_getElem _ _ (by simpa [glist] using gl)]
  simp only [glist, List.getElem_reverse]
  have e : (c.dsubs []).length - 1 - gIdx c d = (c.dsubs []).idxOf d := by
    simp only [gIdx, glist, List.length_reverse]
    omega
  simp only [e]
  exact List.getElem_idxOf il

/-- Subcircuits have smaller gate indices -/
lemma gIdx_lt_gIdx {c d d' : OCircuit n} (dm : d ∈ c.subs) (sub : d' ∈ d.subs) (ne : d' ≠ d) :
    gIdx c d' < gIdx c d := by
  have d'm : d' ∈ c.subs := OCircuit.subs_subset_of_mem dm sub
  have dl : d ∈ c.dsubs [] := by rw [← List.mem_reverse]; exact mem_glist.mpr dm
  have d'l : d' ∈ c.dsubs [] := by rw [← List.mem_reverse]; exact mem_glist.mpr d'm
  have lt := Closed.idxOf_lt c.closed_dsubs_nil (c.dedup_dsubs List.nodup_nil) dl sub ne d'l
  have i1 : (c.dsubs []).idxOf d < (c.dsubs []).length := List.idxOf_lt_length_of_mem dl
  have i2 : (c.dsubs []).idxOf d' < (c.dsubs []).length := List.idxOf_lt_length_of_mem d'l
  simp only [gIdx, glist, List.length_reverse]
  omega

/-- The gate of a slot -/
def slotGate (c : OCircuit n) (k : ℕ) : OCircuit n :=
  (glist c).getD (k % (glist c).length) (.const false)

/-- The input of a slot -/
def slotInput (c : OCircuit n) (k : ℕ) : Fin n → Bool :=
  (inputs n).getD (k / (glist c).length) (fun _ ↦ false)

/-- The number of slots -/
def slots (c : OCircuit n) : ℕ := (inputs n).length * (glist c).length

/-- The canonical slot of an input and a gate -/
def slotOf (c : OCircuit n) (x : Fin n → Bool) (d : OCircuit n) : ℕ :=
  (inputs n).idxOf x * (glist c).length + gIdx c d

lemma slotOf_lt {c d : OCircuit n} {x : Fin n → Bool} (m : d ∈ c.subs) :
    slotOf c x d < slots c := by
  have xl : (inputs n).idxOf x < (inputs n).length := List.idxOf_lt_length_of_mem (mem_inputs x)
  have gl := gIdx_lt m
  have g0 := length_glist_pos c
  simp only [slotOf, slots]
  calc (inputs n).idxOf x * (glist c).length + gIdx c d
      < (inputs n).idxOf x * (glist c).length + (glist c).length := by omega
    _ = ((inputs n).idxOf x + 1) * (glist c).length := by ring
    _ ≤ (inputs n).length * (glist c).length := Nat.mul_le_mul_right _ (by omega)

@[simp] lemma slotGate_slotOf {c d : OCircuit n} {x : Fin n → Bool} (m : d ∈ c.subs) :
    slotGate c (slotOf c x d) = d := by
  have gl := gIdx_lt m
  simp only [slotGate, slotOf, Nat.mul_add_mod_of_lt gl]
  exact getD_gIdx m

@[simp] lemma slotInput_slotOf {c d : OCircuit n} {x : Fin n → Bool} (m : d ∈ c.subs) :
    slotInput c (slotOf c x d) = x := by
  have gl := gIdx_lt m
  have g0 := length_glist_pos c
  simp only [slotInput, slotOf]
  rw [mul_comm, Nat.mul_add_div g0, Nat.div_eq_of_lt gl, Nat.add_zero]
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem (mem_inputs x))]
  exact List.getElem_idxOf _

/-- The oracle pattern produced by a gate (empty for non-queries) -/
def patOf (o : Oracle) (xp : Fin n → Prop) : OCircuit n → List Bool
  | .query qs => qs.map fun q ↦ decide (q.eval o xp)
  | _ => []

/-- The oracle pattern produced at a slot -/
def patAt (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) (k : ℕ) : List Bool :=
  patOf (Oracle.ofBool (overlay bg θ)) (embed (slotInput c k)) (slotGate c k)

/-- Slot `k` discovers the witness of `u` -/
def IsHit (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) (k : ℕ)
    (u : Fin n → Bool) : Prop :=
  k < slots c ∧ θ.1 u = true ∧ patAt bg θ c k = bits u ++ bits (θ.2 u)

/-- Each slot hits at most one input -/
lemma IsHit.unique {bg : List Bool → Prop} {θ : Config n} {c : OCircuit n} {k : ℕ}
    {u u' : Fin n → Bool} (h : IsHit bg θ c k u) (h' : IsHit bg θ c k u') : u = u' :=
  (bits_append_inj (h.2.2.symm.trans h'.2.2)).1

/-- Inputs whose witnesses are discovered somewhere -/
def hitSet (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun u ↦ ∃ k, IsHit bg θ c k u

/-- Slots that first discover some witness -/
def hitSlots (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) : Finset ℕ :=
  (Finset.range (slots c)).filter fun k ↦
    ∃ u, IsHit bg θ c k u ∧ ∀ k', IsHit bg θ c k' u → k ≤ k'

/-- The discovered witnesses -/
def pins (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) :
    (Fin n → Bool) → Option (Fin n → Bool) := fun u ↦
  if ∃ k, IsHit bg θ c k u then some (θ.2 u) else none

/-- The witnesses that stay undiscovered -/
def undiscovered (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) :
    (Fin n → Bool) → (Fin n → Bool) := fun u ↦
  if u ∈ hitSet bg θ c then (fun _ ↦ false) else θ.2 u

/-- Discovered witnesses suffice to reconstruct all evaluations -/
lemma eval_pins (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) (x : Fin n → Bool) :
    c.eval (Oracle.ofBool (pinsOverlay bg (pins bg θ c))) (embed x) =
    c.eval (Oracle.ofBool (overlay bg θ)) (embed x) := by
  refine OCircuit.eval_congr_oracle fun qs m ↦ ?_
  set π := qs.map fun q ↦ decide (q.eval (Oracle.ofBool (overlay bg θ)) (embed x)) with hπ
  have pe : π = patAt bg θ c (slotOf c x (.query qs)) := by
    simp only [patAt, slotGate_slotOf m, slotInput_slotOf m, patOf, hπ]
  constructor
  · intro h
    simp only [pinsOverlay] at h
    split_ifs at h with hl
    · obtain ⟨u, v, pu, e⟩ := h
      simp only [pins] at pu
      split_ifs at pu with hu
      · simp only [Option.some.injEq] at pu
        simp only [overlay, if_pos hl]
        obtain ⟨k, hk⟩ := hu
        exact ⟨u, hk.2.1, by simp [e, pu]⟩
    · simp only [overlay, if_neg hl]
      exact h
  · intro h
    simp only [overlay] at h
    split_ifs at h with hl
    · obtain ⟨u, hu, e⟩ := h
      have hit : IsHit bg θ c (slotOf c x (.query qs)) u :=
        ⟨slotOf_lt m, hu, by rw [← pe, ← e]⟩
      simp only [pinsOverlay, if_pos hl, pins]
      exact ⟨u, θ.2 u, by rw [if_pos ⟨_, hit⟩], e⟩
    · simp only [pinsOverlay, if_neg hl]
      exact h

/-- Each hidden witness is discovered first at exactly one slot -/
lemma card_hitSlots (bg : List Bool → Prop) (θ : Config n) (c : OCircuit n) :
    (hitSlots bg θ c).card = (hitSet bg θ c).card := by
  refine Finset.card_bij (fun k _ ↦ uOf (patAt bg θ c k)) ?_ ?_ ?_
  · intro k hk
    dsimp only
    simp only [hitSlots, Finset.mem_filter] at hk
    obtain ⟨_, u, hu, _⟩ := hk
    have e : uOf (patAt bg θ c k) = u := by rw [hu.2.2]; exact uOf_bits_append
    rw [e]
    simp only [hitSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, k, hu⟩
  · intro k1 h1 k2 h2 e
    dsimp only at e
    simp only [hitSlots, Finset.mem_filter] at h1 h2
    obtain ⟨_, u1, hu1, m1⟩ := h1
    obtain ⟨_, u2, hu2, m2⟩ := h2
    have e1 : uOf (patAt bg θ c k1) = u1 := by rw [hu1.2.2]; exact uOf_bits_append
    have e2 : uOf (patAt bg θ c k2) = u2 := by rw [hu2.2.2]; exact uOf_bits_append
    rw [e1, e2] at e
    subst e
    exact le_antisymm (m1 _ hu2) (m2 _ hu1)
  · intro u hu
    simp only [hitSet, Finset.mem_filter] at hu
    have he : ∃ k, IsHit bg θ c k u := hu.2
    refine ⟨Nat.find he, ?_, ?_⟩
    · simp only [hitSlots, Finset.mem_filter, Finset.mem_range]
      exact ⟨(Nat.find_spec he).1, u, Nat.find_spec he, fun k' hk' ↦ Nat.find_min' he hk'⟩
    · dsimp only
      rw [(Nat.find_spec he).2.2]
      exact uOf_bits_append

lemma slotGate_mem (c : OCircuit n) (k : ℕ) : slotGate c k ∈ c.subs := by
  have h : k % (glist c).length < (glist c).length := Nat.mod_lt _ (length_glist_pos c)
  rw [slotGate, List.getD_eq_getElem _ _ h]
  exact mem_glist.mp (List.getElem_mem h)

lemma gIdx_slotGate (c : OCircuit n) (k : ℕ) :
    gIdx c (slotGate c k) = k % (glist c).length := by
  have hl : (glist c).length = (c.dsubs []).length := by simp [glist]
  have h0 : 0 < (c.dsubs []).length := hl ▸ length_glist_pos c
  have h : k % (glist c).length < (glist c).length := Nat.mod_lt _ (length_glist_pos c)
  rw [slotGate, List.getD_eq_getElem _ _ h]
  simp only [gIdx, glist, List.getElem_reverse, List.length_reverse] at h ⊢
  rw [List.Nodup.idxOf_getElem (c.dedup_dsubs List.nodup_nil)]
  omega

lemma idxOf_slotInput {c : OCircuit n} {k : ℕ} (ks : k < slots c) :
    (inputs n).idxOf (slotInput c k) = k / (glist c).length := by
  have h : k / (glist c).length < (inputs n).length := by
    rw [Nat.div_lt_iff_lt_mul (length_glist_pos c)]
    simpa [slots, mul_comm] using ks
  rw [slotInput, List.getD_eq_getElem _ _ h]
  exact List.Nodup.idxOf_getElem (Finset.nodup_toList _) _ h

/-- Hits transfer between configurations with the same first-discovery slots, given that
earlier patterns agree -/
lemma IsHit.transfer {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n} {k : ℕ}
    {u : Fin n → Bool} (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c)
    (pat : ∀ j, j ≤ k → patAt bg θ₁ c j = patAt bg θ₂ c j)
    (h : IsHit bg θ₁ c k u) : IsHit bg θ₂ c k u := by
  have he : ∃ j, IsHit bg θ₁ c j u := ⟨k, h⟩
  have hj₀ : IsHit bg θ₁ c (Nat.find he) u := Nat.find_spec he
  have j₀k : Nat.find he ≤ k := Nat.find_min' he h
  have mem : Nat.find he ∈ hitSlots bg θ₁ c := by
    simp only [hitSlots, Finset.mem_filter, Finset.mem_range]
    exact ⟨hj₀.1, u, hj₀, fun k' hk' ↦ Nat.find_min' he hk'⟩
  rw [hs] at mem
  simp only [hitSlots, Finset.mem_filter, Finset.mem_range] at mem
  obtain ⟨-, u', hu', -⟩ := mem
  have e := hu'.2.2
  rw [← pat _ j₀k, hj₀.2.2] at e
  obtain ⟨eu, ew⟩ := bits_append_inj e
  subst eu
  refine ⟨h.1, hu'.2.1, ?_⟩
  rw [← pat k le_rfl, h.2.2, ew]

/-- Configurations with the same first-discovery slots produce the same query patterns -/
lemma patAt_congr {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n}
    (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c) (k : ℕ) :
    patAt bg θ₁ c k = patAt bg θ₂ c k := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
    rcases hd : slotGate c k with b | i | ⟨a, b⟩ | qs
    · simp only [patAt, hd]; rfl
    · simp only [patAt, hd]; rfl
    · simp only [patAt, hd]; rfl
    · simp only [patAt, hd, patOf]
      refine List.map_congr_left fun q qm ↦ ?_
      refine decide_eq_decide.mpr (iff_of_eq ?_)
      refine (OCircuit.eval_congr_oracle
        (F := overlay bg θ₂) (G := overlay bg θ₁) fun qs' m' ↦ ?_).symm
      have dm : slotGate c k ∈ c.subs := slotGate_mem c k
      have qsub : (OCircuit.query qs') ∈ (slotGate c k).subs := by
        rw [hd]; exact OCircuit.subs_query qm m'
      have qne : (OCircuit.query qs') ≠ slotGate c k := by
        rw [hd]; exact OCircuit.ne_query_of_mem_subs qm m'
      have qm' : (OCircuit.query qs') ∈ c.subs := OCircuit.subs_subset_of_mem dm qsub
      have k's : slotOf c (slotInput c k) (.query qs') < slots c := slotOf_lt qm'
      have k'k : slotOf c (slotInput c k) (.query qs') < k := by
        by_cases ks : k < slots c
        · have hg := gIdx_lt_gIdx dm qsub qne
          rw [gIdx_slotGate c k] at hg
          have xk := idxOf_slotInput ks
          have dv := Nat.div_add_mod k (glist c).length
          have comm : (k / (glist c).length) * (glist c).length =
              (glist c).length * (k / (glist c).length) := mul_comm _ _
          simp only [slotOf, xk]
          omega
        · simp only [slots] at ks
          simp only [slots] at k's
          omega
      have pe : (qs'.map fun q' ↦
          decide (q'.eval (Oracle.ofBool (overlay bg θ₁)) (embed (slotInput c k)))) =
          patAt bg θ₁ c (slotOf c (slotInput c k) (.query qs')) := by
        simp only [patAt, slotGate_slotOf qm', slotInput_slotOf qm', patOf]
      rw [pe]
      by_cases hl : (patAt bg θ₁ c (slotOf c (slotInput c k) (.query qs'))).length = n + n
      · simp only [overlay, if_pos hl]
        constructor
        · rintro ⟨u, hu, e⟩
          have pk' := IH _ k'k
          have hit2 : IsHit bg θ₂ c (slotOf c (slotInput c k) (.query qs')) u :=
            ⟨k's, hu, by rw [← pk']; exact e⟩
          have hit1 : IsHit bg θ₁ c (slotOf c (slotInput c k) (.query qs')) u :=
            IsHit.transfer hs.symm (fun j hj ↦ (IH j (lt_of_le_of_lt hj k'k)).symm) hit2
          exact ⟨u, hit1.2.1, hit1.2.2⟩
        · rintro ⟨u, hu, e⟩
          have hit1 : IsHit bg θ₁ c (slotOf c (slotInput c k) (.query qs')) u := ⟨k's, hu, e⟩
          have hit2 : IsHit bg θ₂ c (slotOf c (slotInput c k) (.query qs')) u :=
            IsHit.transfer hs (fun j hj ↦ IH j (lt_of_le_of_lt hj k'k)) hit1
          have pk' := IH _ k'k
          exact ⟨u, hit2.2.1, by rw [pk']; exact hit2.2.2⟩
      · simp only [overlay, if_neg hl]

/-- Same first-discovery slots means same discovered inputs -/
lemma hitSet_congr {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n}
    (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c) : hitSet bg θ₁ c = hitSet bg θ₂ c := by
  ext u
  simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.transfer hs fun j _ ↦ patAt_congr hs j⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk.transfer hs.symm fun j _ ↦ (patAt_congr hs j).symm⟩

/-- Same first-discovery slots means same discovered witnesses -/
lemma witness_congr {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n}
    (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c) {u : Fin n → Bool}
    (h : ∃ k, IsHit bg θ₁ c k u) : θ₁.2 u = θ₂.2 u := by
  obtain ⟨k, hk⟩ := h
  have hk2 := hk.transfer hs fun j _ ↦ patAt_congr hs j
  have e := hk.2.2.symm.trans ((patAt_congr hs k).trans hk2.2.2)
  exact (bits_append_inj e).2

/-- Same first-discovery slots means same pins -/
lemma pins_congr {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n}
    (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c) : pins bg θ₁ c = pins bg θ₂ c := by
  funext u
  simp only [pins]
  by_cases h1 : ∃ k, IsHit bg θ₁ c k u
  · have h2 : ∃ k, IsHit bg θ₂ c k u :=
      ⟨h1.choose, h1.choose_spec.transfer hs fun j _ ↦ patAt_congr hs j⟩
    rw [if_pos h1, if_pos h2, witness_congr hs h1]
  · have h2 : ¬∃ k, IsHit bg θ₂ c k u := by
      rintro ⟨k, hk⟩
      exact h1 ⟨k, hk.transfer hs.symm fun j _ ↦ (patAt_congr hs j).symm⟩
    rw [if_neg h1, if_neg h2]

/-- A decided configuration is determined by its first-discovery slots and its undiscovered
witnesses -/
lemma config_eq {bg : List Bool → Prop} {θ₁ θ₂ : Config n} {c : OCircuit n}
    (v₁ : Decides bg c θ₁) (v₂ : Decides bg c θ₂)
    (hs : hitSlots bg θ₁ c = hitSlots bg θ₂ c)
    (hw : undiscovered bg θ₁ c = undiscovered bg θ₂ c) : θ₁ = θ₂ := by
  have hset := hitSet_congr (c := c) hs
  have hpins := pins_congr (c := c) hs
  have hε : θ₁.1 = θ₂.1 := by
    funext x
    have e : c.eval (Oracle.ofBool (overlay bg θ₁)) (embed x) =
        c.eval (Oracle.ofBool (overlay bg θ₂)) (embed x) := by
      rw [← eval_pins bg θ₁ c x, ← eval_pins bg θ₂ c x, hpins]
    have i1 := v₁ x
    have i2 := v₂ x
    rw [e] at i1
    rw [Bool.eq_iff_iff]
    exact i1.symm.trans i2
  have hwit : θ₁.2 = θ₂.2 := by
    funext u
    by_cases hu : u ∈ hitSet bg θ₁ c
    · have hu' := hu
      simp only [hitSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
      exact witness_congr hs hu'
    · have hu2 : u ∉ hitSet bg θ₂ c := hset ▸ hu
      have h1 : undiscovered bg θ₁ c u = θ₁.2 u := by simp [undiscovered, hu]
      have h2 : undiscovered bg θ₂ c u = θ₂.2 u := by simp [undiscovered, hu2]
      rw [← h1, ← h2, hw]
  exact Prod.ext hε hwit

/-- The configurations a circuit decides -/
def decSet (bg : List Bool → Prop) (c : OCircuit n) : Finset (Config n) :=
  Finset.univ.filter fun θ ↦ Decides bg c θ

/-- Within a fiber of `hitSlots`, configurations are counted by their undiscovered witnesses -/
lemma card_fiber_mul_le (bg : List Bool → Prop) (c : OCircuit n) (σ : Finset ℕ) :
    ((decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ).card * (2 ^ n) ^ σ.card ≤
      (2 ^ n) ^ 2 ^ n := by
  set fib := (decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ with hfib
  rcases Finset.eq_empty_or_nonempty fib with he | hne
  · rw [he]
    simp only [Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  obtain ⟨θs, hθs⟩ := hne
  have hmem : ∀ θ ∈ fib, Decides bg c θ ∧ hitSlots bg θ c = σ := by
    intro θ hθ
    simp only [hfib, decSet, Finset.mem_filter, Finset.mem_univ, true_and] at hθ
    exact hθ
  obtain ⟨-, hσ⟩ := hmem θs hθs
  have hcard : σ.card = (hitSet bg θs c).card := by rw [← hσ, card_hitSlots]
  have hle : (hitSet bg θs c).card ≤ 2 ^ n := by
    have h := Finset.card_le_univ (hitSet bg θs c)
    simpa [Finset.card_univ] using h
  have inj : fib.card ≤ (2 ^ n) ^ (2 ^ n - (hitSet bg θs c).card) := by
    have h := Finset.card_le_card_of_injOn (s := fib)
      (f := fun (θ : Config n)
        (u : ((Finset.univ \ hitSet bg θs c : Finset (Fin n → Bool)))) ↦ θ.2 u.val)
      (t := (Finset.univ : Finset (_ → (Fin n → Bool)))) (fun θ _ ↦ Finset.mem_univ _) ?_
    · refine le_trans h ?_
      rw [Finset.card_univ, Fintype.card_fun]
      have hd : Fintype.card ((Finset.univ \ hitSet bg θs c : Finset (Fin n → Bool))) =
          2 ^ n - (hitSet bg θs c).card := by
        rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        congr 1
        simp
      have hc : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      rw [hd, hc]
    · intro θa ha θb hb e
      obtain ⟨va, hσa⟩ := hmem θa ha
      obtain ⟨vb, hσb⟩ := hmem θb hb
      have hsab : hitSlots bg θa c = hitSlots bg θb c := by rw [hσa, hσb]
      have hseta : hitSet bg θa c = hitSet bg θs c := hitSet_congr (by rw [hσa, hσ])
      have hsetb : hitSet bg θb c = hitSet bg θs c := hitSet_congr (by rw [hσb, hσ])
      refine config_eq va vb hsab ?_
      funext u
      by_cases hu : u ∈ hitSet bg θs c
      · simp [undiscovered, hseta, hsetb, hu]
      · have hh := congrFun e ⟨u, by simp [hu]⟩
        simp only [] at hh
        simp [undiscovered, hseta, hsetb, hu, hh]
  calc fib.card * (2 ^ n) ^ σ.card
      ≤ (2 ^ n) ^ (2 ^ n - (hitSet bg θs c).card) * (2 ^ n) ^ σ.card :=
        Nat.mul_le_mul_right _ inj
    _ = (2 ^ n) ^ 2 ^ n := by
        rw [← pow_add, hcard]
        congr 1
        omega

/-- Each circuit decides few configurations -/
lemma card_decSet_le (bg : List Bool → Prop) (c : OCircuit n) {s : ℕ} (cs : c.size ≤ s) :
    (decSet bg c).card ≤ 4 ^ s * (2 ^ n) ^ 2 ^ n := by
  have part : (decSet bg c).card =
      ∑ σ ∈ (Finset.range (slots c)).powerset,
        ((decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ).card := by
    refine Finset.card_eq_sum_card_fiberwise fun θ _ ↦
      Finset.mem_coe.mpr (Finset.mem_powerset.mpr fun k hk ↦ ?_)
    simp only [hitSlots, Finset.mem_filter] at hk
    exact hk.1
  have main : (decSet bg c).card * (2 ^ n) ^ slots c ≤
      (2 ^ n) ^ 2 ^ n * (2 ^ n + 1) ^ slots c := by
    rw [part, Finset.sum_mul]
    have step : ∀ σ ∈ (Finset.range (slots c)).powerset,
        ((decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ).card * (2 ^ n) ^ slots c ≤
        (2 ^ n) ^ 2 ^ n * ((2 ^ n) ^ (slots c - σ.card) * 1 ^ σ.card) := by
      intro σ hσ
      have σs : σ.card ≤ slots c := by
        have h := Finset.card_le_card (Finset.mem_powerset.mp hσ)
        simpa using h
      have e : (2 ^ n : ℕ) ^ slots c = (2 ^ n) ^ σ.card * (2 ^ n) ^ (slots c - σ.card) := by
        rw [← pow_add]
        congr 1
        omega
      calc ((decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ).card * (2 ^ n) ^ slots c
          = (((decSet bg c).filter fun θ ↦ hitSlots bg θ c = σ).card * (2 ^ n) ^ σ.card) *
            (2 ^ n) ^ (slots c - σ.card) := by rw [e, mul_assoc]
        _ ≤ (2 ^ n) ^ 2 ^ n * (2 ^ n) ^ (slots c - σ.card) :=
            Nat.mul_le_mul_right _ (card_fiber_mul_le bg c σ)
        _ = (2 ^ n) ^ 2 ^ n * ((2 ^ n) ^ (slots c - σ.card) * 1 ^ σ.card) := by
            rw [one_pow, mul_one]
    refine le_trans (Finset.sum_le_sum step) ?_
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    have he : ∀ σ ∈ (Finset.range (slots c)).powerset,
        (2 ^ n : ℕ) ^ (slots c - σ.card) * 1 ^ σ.card =
        (∏ _i ∈ σ, (1 : ℕ)) * ∏ _i ∈ Finset.range (slots c) \ σ, (2 ^ n : ℕ) := by
      intro σ hσ
      have hsub : σ ⊆ Finset.range (slots c) := Finset.mem_powerset.mp hσ
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.card_range,
        Finset.inter_eq_left.mpr hsub, one_pow, mul_one, one_mul]
    rw [Finset.sum_congr rfl he, ← Finset.prod_add]
    rw [Finset.prod_const, Finset.card_range, Nat.add_comm 1 (2 ^ n)]
  have hG : (glist c).length ≤ s := le_trans (length_glist_le c) cs
  have pow4 : (2 ^ n + 1 : ℕ) ^ slots c ≤ 4 ^ s * (2 ^ n) ^ slots c := by
    have hs : slots c = 2 ^ n * (glist c).length := by
      simp only [slots, length_inputs]
    have e1 : (2 ^ n + 1 : ℕ) ^ slots c = ((2 ^ n + 1) ^ 2 ^ n) ^ (glist c).length := by
      rw [hs, pow_mul]
    have e2 : ((2 ^ n : ℕ)) ^ slots c = ((2 ^ n) ^ 2 ^ n) ^ (glist c).length := by
      rw [hs, pow_mul]
    rw [e1, e2]
    calc ((2 ^ n + 1 : ℕ) ^ 2 ^ n) ^ (glist c).length
        ≤ (4 * (2 ^ n) ^ 2 ^ n) ^ (glist c).length :=
          Nat.pow_le_pow_left (Nat.add_one_pow_le_four_mul _) _
      _ = 4 ^ (glist c).length * ((2 ^ n) ^ 2 ^ n) ^ (glist c).length := by rw [mul_pow]
      _ ≤ 4 ^ s * ((2 ^ n) ^ 2 ^ n) ^ (glist c).length :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hG)
  have final : (decSet bg c).card * (2 ^ n) ^ slots c ≤
      (4 ^ s * (2 ^ n) ^ 2 ^ n) * (2 ^ n) ^ slots c :=
    calc (decSet bg c).card * (2 ^ n) ^ slots c
        ≤ (2 ^ n) ^ 2 ^ n * (2 ^ n + 1) ^ slots c := main
      _ ≤ (2 ^ n) ^ 2 ^ n * (4 ^ s * (2 ^ n) ^ slots c) := Nat.mul_le_mul_left _ pow4
      _ = (4 ^ s * (2 ^ n) ^ 2 ^ n) * (2 ^ n) ^ slots c := by ring
  exact Nat.le_of_mul_le_mul_right final (by positivity)

/-- Interpret a bitstring as a number, with a leading sentinel to make it injective -/
def natOf : List Bool → ℕ
  | [] => 1
  | b :: l => 2 * natOf l + cond b 1 0

lemma natOf_pos (l : List Bool) : 1 ≤ natOf l := by
  induction l with
  | nil => simp [natOf]
  | cons b l h => simp only [natOf]; omega

lemma natOf_injective : Function.Injective natOf := by
  intro l1 l2 e
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b l =>
      have h := natOf_pos l
      simp only [natOf] at e
      cases b <;> simp at e <;> omega
  | cons b1 l1 ih =>
    cases l2 with
    | nil =>
      have h := natOf_pos l1
      simp only [natOf] at e
      cases b1 <;> simp at e
      omega
    | cons b2 l2 =>
      simp only [natOf] at e
      have h1 := natOf_pos l1
      have h2 := natOf_pos l2
      cases b1 <;> cases b2 <;> simp at e <;> first
        | omega
        | (rw [ih (show natOf l1 = natOf l2 by omega)])

lemma natOf_lt (l : List Bool) : natOf l < 2 ^ (l.length + 1) := by
  induction l with
  | nil => simp [natOf]
  | cons b l h =>
    simp only [natOf, List.length_cons]
    have e : 2 ^ (l.length + 1 + 1) = 2 * 2 ^ (l.length + 1) := by ring
    rw [e]
    cases b <;> simp <;> omega

/-- Encodings of small circuits are small numbers -/
lemma natOf_enc_lt {c : OCircuit n} {s : ℕ} (hc : c.size ≤ s) :
    natOf (Code.enc c) < 2 ^ (5 * (s + n + 2) ^ 2 + 1) := by
  refine lt_of_lt_of_le (natOf_lt _) (Nat.pow_le_pow_right (by norm_num) ?_)
  have hl := c.length_enc_le
  have mono : 5 * (c.size + n + 2) ^ 2 ≤ 5 * (s + n + 2) ^ 2 := by
    have h := Nat.pow_le_pow_left (show c.size + n + 2 ≤ s + n + 2 by omega) 2
    omega
  omega

/-- Circuits of bounded size form a finite set -/
lemma finite_smallCircuits (n s : ℕ) : {c : OCircuit n | c.size ≤ s}.Finite := by
  have himg : Set.MapsTo (fun c : OCircuit n ↦ natOf (Code.enc c)) {c | c.size ≤ s}
      (Set.Iio (2 ^ (5 * (s + n + 2) ^ 2 + 1))) := fun c hc ↦ Set.mem_Iio.mpr (natOf_enc_lt hc)
  exact Set.Finite.of_finite_image
    (Set.Finite.subset (Set.finite_Iio _) (Set.mapsTo_iff_image_subset.mp himg))
    (Function.Injective.injOn (natOf_injective.comp Code.enc_injective))

/-- The circuits of bounded size -/
noncomputable def smallCircuits (n s : ℕ) : Finset (OCircuit n) :=
  (finite_smallCircuits n s).toFinset

@[simp] lemma mem_smallCircuits {c : OCircuit n} {s : ℕ} :
    c ∈ smallCircuits n s ↔ c.size ≤ s := by
  simp [smallCircuits]

/-- There are few small circuits -/
lemma card_smallCircuits (n s : ℕ) :
    (smallCircuits n s).card ≤ 2 ^ (5 * (s + n + 2) ^ 2 + 1) := by
  have h := Finset.card_le_card_of_injOn (f := fun c : OCircuit n ↦ natOf (Code.enc c))
    (s := smallCircuits n s) (t := Finset.range (2 ^ (5 * (s + n + 2) ^ 2 + 1)))
    (fun c hc ↦ Finset.mem_range.mpr (natOf_enc_lt (mem_smallCircuits.mp hc)))
    (Function.Injective.injOn (natOf_injective.comp Code.enc_injective))
  simpa using h

/-- If circuits are small enough, some configuration defeats all of them at once -/
lemma exists_hard_config (bg : List Bool → Prop) {n s : ℕ}
    (cond : 5 * (s + n + 2) ^ 2 + 2 * s + 2 ≤ 2 ^ n) :
    ∃ θ : Config n, ∀ c : OCircuit n, c.size ≤ s → ¬ Decides bg c θ := by
  by_contra h
  push_neg at h
  have cover : (Finset.univ : Finset (Config n)) ⊆
      (smallCircuits n s).biUnion (fun c ↦ decSet bg c) := by
    intro θ _
    obtain ⟨c, cs, dc⟩ := h θ
    rw [Finset.mem_biUnion]
    exact ⟨c, mem_smallCircuits.mpr cs, by simp [decSet, dc]⟩
  have hcard := le_trans (Finset.card_le_card cover) Finset.card_biUnion_le
  have huniv : (Finset.univ : Finset (Config n)).card = 2 ^ 2 ^ n * (2 ^ n) ^ 2 ^ n := by
    rw [Finset.card_univ]
    have e : Fintype.card (Config n) =
        Fintype.card (((Fin n → Bool) → Bool) × ((Fin n → Bool) → (Fin n → Bool))) := rfl
    rw [e]
    simp
  have hsum : ∑ c ∈ smallCircuits n s, (decSet bg c).card ≤
      2 ^ (5 * (s + n + 2) ^ 2 + 1) * (4 ^ s * (2 ^ n) ^ 2 ^ n) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ (4 ^ s * (2 ^ n) ^ 2 ^ n)
      fun c hc ↦ card_decSet_le bg c (mem_smallCircuits.mp hc)) ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_smallCircuits n s)
  have hb := le_trans (huniv ▸ hcard) hsum
  have e4 : (4 : ℕ) ^ s = 2 ^ (2 * s) := by rw [pow_mul]; norm_num
  have hb2 : 2 ^ 2 ^ n * (2 ^ n) ^ 2 ^ n ≤
      2 ^ (5 * (s + n + 2) ^ 2 + 1 + 2 * s) * (2 ^ n) ^ 2 ^ n := by
    calc 2 ^ 2 ^ n * (2 ^ n) ^ 2 ^ n
        ≤ 2 ^ (5 * (s + n + 2) ^ 2 + 1) * (4 ^ s * (2 ^ n) ^ 2 ^ n) := hb
      _ = 2 ^ (5 * (s + n + 2) ^ 2 + 1 + 2 * s) * (2 ^ n) ^ 2 ^ n := by
          rw [e4]
          ring
  have hexp : (2 : ℕ) ^ 2 ^ n ≤ 2 ^ (5 * (s + n + 2) ^ 2 + 1 + 2 * s) :=
    Nat.le_of_mul_le_mul_right hb2 (by positivity)
  have hle := (Nat.pow_le_pow_iff_right (by norm_num)).mp hexp
  omega

/-- Base case for `lin_lt_two_pow` -/
lemma lin_lt_two_pow_base (j : ℕ) : (2 * j + 4) * (j + 1) < 2 ^ (2 * j + 4) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have e : 2 * (j + 1) + 4 = (2 * j + 4) + 2 := by ring
    rw [e, pow_add]
    have e1 : (2 * j + 4 + 2) * (j + 1 + 1) = 2 * (j * j) + 10 * j + 12 := by ring
    have e2 : 4 * ((2 * j + 4) * (j + 1)) = 8 * (j * j) + 24 * j + 16 := by ring
    have e3 : 2 ^ (2 * j + 4) * 2 ^ 2 = 4 * 2 ^ (2 * j + 4) := by ring
    rw [e3]
    omega

/-- Linear functions grow slower than `2 ^ t` -/
lemma lin_lt_two_pow {j t : ℕ} (h : 2 * j + 4 ≤ t) : t * (j + 1) < 2 ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht : 2 * j + 4 ≤ t
    · have h1 := ih ht
      have h2 : j + 1 ≤ 2 ^ t := by
        have h3 : j + 1 < t := by omega
        have h4 : t < 2 ^ t := Nat.lt_two_pow_self
        omega
      have e : (t + 1) * (j + 1) = t * (j + 1) + (j + 1) := by ring
      rw [e, pow_succ]
      omega
    · have e : t + 1 = 2 * j + 4 := by omega
      rw [e]
      exact lin_lt_two_pow_base j

/-- Polynomials grow slower than `2 ^ n`, with arbitrarily large witnesses -/
lemma exists_pow_lt_two_pow (j prev : ℕ) : ∃ n, prev < n ∧ (n + 1) ^ j < 2 ^ n := by
  refine ⟨2 ^ (2 * j + 4 + prev), ?_, ?_⟩
  · calc prev ≤ 2 * j + 4 + prev := by omega
      _ < 2 ^ (2 * j + 4 + prev) := Nat.lt_two_pow_self
  · have h1 : (2 ^ (2 * j + 4 + prev) + 1 : ℕ) ≤ 2 ^ (2 * j + 4 + prev + 1) := by
      rw [pow_succ]
      have h2 : 1 ≤ (2 : ℕ) ^ (2 * j + 4 + prev) := Nat.one_le_two_pow
      omega
    have hj : (2 * j + 4 + prev + 1) * j ≤ (2 * j + 4 + prev) * (j + 1) := by
      have e1 : (2 * j + 4 + prev + 1) * j = (2 * j + 4 + prev) * j + j := by ring
      have e2 : (2 * j + 4 + prev) * (j + 1) = (2 * j + 4 + prev) * j + (2 * j + 4 + prev) := by
        ring
      omega
    calc (2 ^ (2 * j + 4 + prev) + 1 : ℕ) ^ j
        ≤ (2 ^ (2 * j + 4 + prev + 1)) ^ j := Nat.pow_le_pow_left h1 j
      _ = 2 ^ ((2 * j + 4 + prev + 1) * j) := by rw [← pow_mul]
      _ ≤ 2 ^ ((2 * j + 4 + prev) * (j + 1)) := Nat.pow_le_pow_right (by norm_num) hj
      _ < 2 ^ 2 ^ (2 * j + 4 + prev) :=
          Nat.pow_lt_pow_right (by norm_num) (lin_lt_two_pow (by omega))

/-- Scales exist satisfying the counting condition -/
lemma exists_good_scale (k prev : ℕ) :
    ∃ n, prev < n ∧
      5 * ((n + 1) ^ k + n + 2) ^ 2 + 2 * (n + 1) ^ k + 2 ≤ 2 ^ n := by
  obtain ⟨n, np, hn⟩ := exists_pow_lt_two_pow (2 * k + 8) prev
  refine ⟨n, np, le_trans ?_ (le_of_lt hn)⟩
  have hA : (n + 1) ^ k + n + 2 ≤ 3 * (n + 1) ^ (k + 1) := by
    have h1 : (n + 1) ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega) _
    have h2 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsq : ((n + 1) ^ k + n + 2) ^ 2 ≤ 9 * ((n + 1) ^ (k + 1)) ^ 2 := by
    calc ((n + 1) ^ k + n + 2) ^ 2 ≤ (3 * (n + 1) ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hA 2
      _ = 9 * ((n + 1) ^ (k + 1)) ^ 2 := by ring
  have hB2 : ((n + 1) ^ (k + 1)) ^ 2 = (n + 1) ^ (2 * k + 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hA2 : (n + 1) ^ k ≤ (n + 1) ^ (2 * k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h49 : 49 * (n + 1) ^ (2 * k + 2) ≤ (n + 1) ^ (2 * k + 8) := by
    have h64 : 49 ≤ (n + 1) ^ 6 := by
      calc (49 : ℕ) ≤ 2 ^ 6 := by norm_num
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left (by omega) _
    calc 49 * (n + 1) ^ (2 * k + 2) ≤ (n + 1) ^ 6 * (n + 1) ^ (2 * k + 2) :=
          Nat.mul_le_mul_right _ h64
      _ = (n + 1) ^ (2 * k + 8) := by
          rw [← pow_add]
          congr 1
          ring
  have hone : 1 ≤ (n + 1) ^ (2 * k + 2) := Nat.one_le_pow _ _ (by omega)
  rw [hB2] at hsq
  omega

/-- The scales at which we hide witnesses -/
noncomputable def nseq : ℕ → ℕ
  | 0 => (exists_good_scale 0 0).choose
  | k + 1 => (exists_good_scale (k + 1) (max (nseq k) ((nseq k + 1) ^ k))).choose

/-- Scales satisfy the counting condition -/
lemma nseq_cond (k : ℕ) :
    5 * ((nseq k + 1) ^ k + nseq k + 2) ^ 2 + 2 * (nseq k + 1) ^ k + 2 ≤ 2 ^ nseq k := by
  cases k with
  | zero => exact (exists_good_scale 0 0).choose_spec.2
  | succ k => exact (exists_good_scale (k + 1) _).choose_spec.2

lemma max_lt_nseq_succ (k : ℕ) : max (nseq k) ((nseq k + 1) ^ k) < nseq (k + 1) :=
  (exists_good_scale (k + 1) (max (nseq k) ((nseq k + 1) ^ k))).choose_spec.1

/-- Scales grow -/
lemma nseq_lt_succ (k : ℕ) : nseq k < nseq (k + 1) :=
  lt_of_le_of_lt (le_max_left _ _) (max_lt_nseq_succ k)

/-- Previous circuit budgets stay below the next scale -/
lemma pow_nseq_le_succ (k : ℕ) : (nseq k + 1) ^ k ≤ nseq (k + 1) :=
  le_of_lt (lt_of_le_of_lt (le_max_right _ _) (max_lt_nseq_succ k))

lemma nseq_mono : StrictMono nseq := strictMono_nat_of_lt_succ nseq_lt_succ

/-- Scales are positive -/
lemma nseq_pos (k : ℕ) : 1 ≤ nseq k := by
  by_contra h
  have h0 : nseq k = 0 := by omega
  have hc := nseq_cond k
  rw [h0] at hc
  simp only [pow_zero] at hc
  omega

/-- The background formed by previously chosen stages -/
def bgOf (p : (i : ℕ) → Config (nseq i)) (j : ℕ) : List Bool → Prop := fun l ↦
  ∃ i, i < j ∧ l.length = nseq i + nseq i ∧
    ∃ u, (p i).1 u = true ∧ l = bits u ++ bits ((p i).2 u)

lemma bgOf_congr {p q : (i : ℕ) → Config (nseq i)} {j : ℕ} (h : ∀ i, i < j → p i = q i) :
    bgOf p j = bgOf q j := by
  funext l
  simp only [bgOf]
  refine propext (exists_congr fun i ↦ and_congr_right fun hij ↦ ?_)
  rw [h i hij]

/-- Stage configurations, chosen recursively to defeat all small circuits -/
noncomputable def prefixes : ℕ → (i : ℕ) → Config (nseq i)
  | 0 => fun _ ↦ (fun _ ↦ false, fun _ _ ↦ false)
  | j + 1 => fun i ↦
    if h : i = j then
      h ▸ (exists_hard_config (bgOf (prefixes j) j) (nseq_cond j)).choose
    else prefixes j i

/-- The chosen configuration at each stage -/
noncomputable def θseq (j : ℕ) : Config (nseq j) := prefixes (j + 1) j

/-- Earlier prefixes agree with the chosen configurations -/
lemma prefixes_eq (j i : ℕ) (h : i < j) : prefixes j i = θseq i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i = j
    · subst hij
      rfl
    · have e : prefixes (j + 1) i = prefixes j i := by
        simp only [prefixes]
        rw [dif_neg hij]
      rw [e]
      exact ih (by omega)

/-- The chosen configuration defeats all small circuits over its stage background -/
lemma θseq_hard (j : ℕ) {c : OCircuit (nseq j)} (cs : c.size ≤ (nseq j + 1) ^ j) :
    ¬Decides (bgOf θseq j) c (θseq j) := by
  have h := (exists_hard_config (bgOf (prefixes j) j) (nseq_cond j)).choose_spec
  have e : θseq j = (exists_hard_config (bgOf (prefixes j) j) (nseq_cond j)).choose := by
    show prefixes (j + 1) j = _
    simp [prefixes]
  have hbg : bgOf (prefixes j) j = bgOf θseq j := bgOf_congr fun i hi ↦ prefixes_eq j i hi
  rw [e, ← hbg]
  exact h c cs

/-- All hidden strings, across all stages -/
def sepPred : List Bool → Prop := fun l ↦
  ∃ j, l.length = nseq j + nseq j ∧ ∃ u, (θseq j).1 u = true ∧ l = bits u ++ bits ((θseq j).2 u)

/-- Short strings only see one stage over its background -/
lemma sepPred_agree (j : ℕ) {l : List Bool} (hl : l.length < nseq (j + 1) + nseq (j + 1)) :
    overlay (bgOf θseq j) (θseq j) l ↔ sepPred l := by
  simp only [overlay, sepPred]
  split_ifs with he
  · constructor
    · rintro ⟨u, hu, e⟩
      exact ⟨j, he, u, hu, e⟩
    · rintro ⟨j', he', hu⟩
      have hj : j' = j := by
        have hn : nseq j' = nseq j := by omega
        exact nseq_mono.injective hn
      subst hj
      exact hu
  · simp only [bgOf]
    constructor
    · rintro ⟨i, hij, hl', hu⟩
      exact ⟨i, hl', hu⟩
    · rintro ⟨j', hl', hu⟩
      refine ⟨j', ?_, hl', hu⟩
      rcases lt_trichotomy j' j with h | h | h
      · exact h
      · exact absurd (h ▸ hl') he
      · have hm : nseq (j + 1) ≤ nseq j' := nseq_mono.le_iff_le.mpr (by omega)
        omega

/-- Small circuits at a stage's scale evaluate the same under the full oracle and the stage
overlay -/
lemma eval_sepPred (j : ℕ) {c : OCircuit (nseq j)} (cs : c.size ≤ (nseq j + 1) ^ j)
    (xp : Fin (nseq j) → Prop) :
    c.eval (Oracle.ofBool sepPred) xp =
    c.eval (Oracle.ofBool (overlay (bgOf θseq j) (θseq j))) xp := by
  refine OCircuit.eval_congr_oracle fun qs m ↦ ?_
  have harity : (OCircuit.query qs).gate_size ≤ c.size := OCircuit.gate_size_le_size m
  simp only [OCircuit.gate_size] at harity
  have hlen : (qs.map fun q ↦
      decide (q.eval (Oracle.ofBool (overlay (bgOf θseq j) (θseq j))) xp)).length <
      nseq (j + 1) + nseq (j + 1) := by
    simp only [List.length_map]
    have hs := pow_nseq_le_succ j
    have hp := nseq_pos (j + 1)
    omega
  exact (sepPred_agree j hlen).symm

/-- The oracle pattern of a query on a concatenated input -/
lemma pattern_concat {x : Fin n → Bool} {y : Fin n → Prop} :
    ((List.finRange (n + n)).map fun i ↦ decide (concat (embed x) y i)) =
    bits x ++ ((List.finRange n).map fun i ↦ decide (y i)) := by
  refine List.ext_getElem (by simp [bits]) fun i h1 h2 ↦ ?_
  simp only [List.length_map, List.length_finRange] at h1
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa [bits] using hi)]
    simp only [List.getElem_map, List.getElem_finRange, bits, concat, embed, Fin.cast_mk,
      Fin.val_mk]
    simp only [dif_pos hi]
    simp
  · rw [List.getElem_append_right (by simpa [bits] using hi)]
    simp only [List.getElem_map, List.getElem_finRange, bits, concat, List.length_map,
      List.length_finRange, Fin.cast_mk, Fin.val_mk]
    simp only [dif_neg hi]

/-- The verifier family: guess a witness and ask the oracle -/
def verify (m : ℕ) : OCircuit (m + m) :=
  .query ((List.finRange (m + m)).map .leaf)

/-- The separating language: inputs where the verifier can find a witness -/
def sepL : Lang := fun m ↦ {xp | ∃ y, (verify m).eval (Oracle.ofBool sepPred) (concat xp y)}

/-- The separating language has an efficient verifier -/
lemma sepL_mem_ONPpoly : sepL ∈ ONPpoly (Oracle.ofBool sepPred) := by
  refine ⟨3, fun m ↦ ⟨verify m, ?_, fun x ↦ Iff.rfl⟩⟩
  unfold verify
  refine le_trans (OCircuit.size_query_le _ ?_) ?_
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨i, _, e⟩ := hq
    rw [← e]
    exact ⟨OCircuit.subs_leaf i, rfl⟩
  · have hc := List.toFinset_card_le ((List.finRange (m + m)).map (OCircuit.leaf (n := m + m)))
    simp only [List.length_map, List.length_finRange] at hc ⊢
    have e3 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
    have e1 : m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
    omega

/-- At its scales, the separating language equals the hidden configuration -/
lemma sepL_scale (k : ℕ) (x : Fin (nseq k) → Bool) :
    embed x ∈ sepL (nseq k) ↔ (θseq k).1 x = true := by
  simp only [sepL, mem_setOf_eq, verify]
  constructor
  · rintro ⟨y, hy⟩
    simp only [OCircuit.eval, Oracle.ofBool, List.map_map, Function.comp_def] at hy
    rw [pattern_concat] at hy
    obtain ⟨j', hl, u, hu, he⟩ := hy
    have hlen : (bits x ++ ((List.finRange (nseq k)).map fun i ↦ decide (y i))).length =
        nseq k + nseq k := by simp [bits]
    have hj : j' = k := nseq_mono.injective (by omega)
    subst hj
    obtain ⟨exu, -⟩ := bits_append_inj he
    rw [exu]
    exact hu
  · intro hx
    refine ⟨embed ((θseq k).2 x), ?_⟩
    simp only [OCircuit.eval, Oracle.ofBool, List.map_map, Function.comp_def]
    rw [pattern_concat]
    refine ⟨k, by simp [bits], x, hx, ?_⟩
    congr 1
    simp only [bits, embed]
    refine List.map_congr_left fun i _ ↦ ?_
    simp

/-- The separating language has no efficient decision circuits -/
lemma sepL_not_OPpoly : sepL ∉ OPpoly (Oracle.ofBool sepPred) := by
  rintro ⟨k, hc⟩
  obtain ⟨c, cs, hdec⟩ := hc (nseq k)
  refine θseq_hard k cs fun x ↦ ?_
  rw [← eval_sepPred k cs (embed x), ← sepL_scale k x]
  exact (hdec (embed x)).symm

/-- Relative to the witness-hiding oracle, `P/poly ≠ NP/poly` -/
theorem OPpoly_ne_ONPpoly : ∃ o : Oracle, OPpoly o ≠ ONPpoly o := by
  refine ⟨Oracle.ofBool sepPred, fun e ↦ ?_⟩
  exact sepL_not_OPpoly (e ▸ sepL_mem_ONPpoly)

/-- Our statement of `P/poly ≠ NP/poly` does not relativize: oracles can move it each way, so
any proof must break under relativization -/
theorem Ppoly_ne_NPpoly_does_not_relativize :
    (∃ o : Oracle, OPpoly o = ONPpoly o) ∧ (∃ o : Oracle, OPpoly o ≠ ONPpoly o) :=
  ⟨⟨powerful ⊤, OPpoly_powerful⟩, OPpoly_ne_ONPpoly⟩
