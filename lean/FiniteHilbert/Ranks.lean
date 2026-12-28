import FiniteHilbert.OrderCounts
import Mathlib.Order.Grade
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Interval.Finset.Basic

/-!
# Maximal chains and ranks of a finite degeneration order

A chain is counted by its number of arrows. We index from the special
endpoint, so the covers point from index i+1 to index i.
-/

noncomputable section
namespace FiniteHilbert

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

def HasLength (P : Type*) [PartialOrder P] (n : ℕ) : Prop :=
  ∃ f : ℕ → P, IsMin (f 0) ∧ IsMax (f n) ∧ ∀ i < n, f i ⋖ f (i+1)

theorem HasLength.map {n : ℕ} (h : HasLength P n) (e : P ≃o Q) : HasLength Q n := by
  obtain ⟨f,hb,ht,hf⟩ := h
  exact ⟨e ∘ f,e.isMin_apply.mpr hb,e.isMax_apply.mpr ht,
    fun i hi ↦ (apply_covBy_apply_iff e).mpr (hf i hi)⟩

theorem length_congr (e : P ≃o Q) (n : ℕ) : HasLength Q n ↔ HasLength P n :=
  ⟨fun h ↦ h.map e.symm,fun h ↦ h.map e⟩

/-- Each upward step increases the value by one. -/
def UnitSteps (r : P → ℕ) : Prop :=
  ∀ ⦃a b⦄, a ⋖ b → r a + 1 = r b

theorem UnitSteps.along {r : P → ℕ} (hr : UnitSteps r)
    {n : ℕ} {f : ℕ → P} (h : ∀ i < n, f i ⋖ f (i+1)) : r (f 0) + n = r (f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,ih (fun i hi ↦ h i (by omega)),hr (h n (by omega))]

theorem UnitSteps.of_grade [GradeOrder ℕ P] : UnitSteps (grade ℕ : P → ℕ) :=
  fun _ _ h ↦ Order.succ_eq_iff_covBy.mpr (GradeOrder.covBy_grade h)

theorem UnitSteps.mono [Finite P] {r : P → ℕ} (hr : UnitSteps r) : StrictMono r := by
  letI := LocallyFiniteOrder.ofFiniteIcc (α := P) (fun _ _ ↦ Set.toFinite _)
  exact (strictMono_iff_forall_covBy r).mpr fun _ _ h ↦ hr h ▸ Nat.lt_succ_self _

/-- The possible ranks at maximal vertices are specified by L. -/
def Ranks (P : Type*) [PartialOrder P] (L : ℕ → Prop) : Prop :=
  ∃ r : P → ℕ, UnitSteps r ∧ (∀ a, IsMin a → r a = 0) ∧
    ∀ n, (∃ a, IsMax a ∧ r a = n) ↔ L n

namespace Ranks

variable {L : ℕ → Prop}

theorem map (h : Ranks P L) (e : P ≃o Q) : Ranks Q L := by
  obtain ⟨r,hr,hb,ht⟩ := h
  refine ⟨r ∘ e.symm,fun _ _ h ↦ hr ((apply_covBy_apply_iff e.symm).mpr h),
    fun x hx ↦ hb _ (e.symm.isMin_apply.mpr hx),?_⟩
  intro n
  rw [← ht]
  constructor
  · rintro ⟨a,ha,he⟩
    exact ⟨e.symm a,e.symm.isMax_apply.mpr ha,he⟩
  rintro ⟨a,ha,he⟩
  exact ⟨e a,e.isMax_apply.mpr ha,by simpa using he⟩

theorem unique {r : P → ℕ} (hr : UnitSteps r) {a b : P} (ha : IsBot a) (hb : IsTop b)
    (h0 : r a = 0) {n : ℕ} (hn : r b = n) : Ranks P (· = n) := by
  refine ⟨r,hr,fun x hx ↦ (hx.eq_of_le (ha x)) ▸ h0,fun i ↦ ?_⟩
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [← hx.eq_of_ge (hb x),hn]
  rintro rfl
  exact ⟨b,hb.isMax,hn⟩

theorem gradeMin [Finite P] (h : Ranks P L) : Nonempty (GradeMinOrder ℕ P) := by
  obtain ⟨r,hr,hb,_⟩ := h
  letI : GradeOrder ℕ P :=
    ⟨r,hr.mono,fun _ _ h ↦ Order.succ_eq_iff_covBy.mp (hr h)⟩
  refine ⟨⟨fun {a} ha ↦ ?_⟩⟩
  change IsMin (r a)
  rw [hb _ ha]
  exact isBot_zero.isMin

theorem lengths [Finite P] (h : Ranks P L) (n : ℕ) : HasLength P n ↔ L n := by
  obtain ⟨r,hr,hb,ht⟩ := h
  rw [← ht]
  constructor
  · rintro ⟨f,h0,hn,hf⟩
    exact ⟨f n,hn,by rw [← hr.along hf,hb _ h0,zero_add]⟩
  rintro ⟨a,ha,rfl⟩
  obtain ⟨b,hba,hm⟩ := Finite.exists_le_minimal (p := fun _ ↦ True) (a := a) trivial
  have hmin : IsMin b := fun _ h ↦ hm.2 trivial h
  obtain ⟨f,h0,m,he,hf⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le hba
  have hm' := hr.along hf
  rw [h0,he,hb _ hmin,zero_add] at hm'
  rw [← hm']
  exact ⟨f,h0.symm ▸ hmin,he.symm ▸ ha,hf⟩

theorem fin (n : ℕ) (hn : 1 ≤ n) : Ranks (Fin n) (· = n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    exact unique (r := Fin.val) (fun _ _ h ↦ (chain_cov _ _).mp h)
      (a := 0) (b := Fin.last n) Fin.zero_le Fin.le_last rfl rfl

end Ranks
end FiniteHilbert
