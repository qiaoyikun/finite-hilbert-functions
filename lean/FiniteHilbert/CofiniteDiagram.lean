import FiniteHilbert.OrderCounts
import Mathlib.Data.Set.Finite.Lattice

/-!
# A repeated maximal vertex and the finite exceptional diagram

The definitions use only the order. A vertex lies in the common
lower set if infinitely many vertices lie strictly above it.
-/
noncomputable section
namespace FiniteHilbert.CofiniteDiagram

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
variable {a b : P}

def common (P : Type*) [PartialOrder P] : Set P := {b | (Set.Ioi b).Infinite}

def typical (P : Type*) [PartialOrder P] : Set P :=
  {a | IsMax a ∧ Set.Iio a = common P}

def exceptional (P : Type*) [PartialOrder P] : Set P := (typical P)ᶜ

theorem common_lower (P : Type*) [PartialOrder P] : IsLowerSet (common P) :=
  fun _ _ h hi ↦ Set.Infinite.mono (Set.Ioi_subset_Ioi h) hi

theorem exceptional_lower (P : Type*) [PartialOrder P] : IsLowerSet (exceptional P) := by
  intro x y h hy hx
  exact hy ((le_antisymm h (hx.1 h)) ▸ hx)

theorem common_subset (P : Type*) [PartialOrder P] : common P ⊆ exceptional P := by
  intro x hx ht
  obtain ⟨y,hy⟩ := Set.Infinite.nonempty hx
  exact isMax_iff_forall_not_lt.mp ht.1 y hy

theorem common_iff (ha : a ∈ typical P) : b < a ↔ b ∈ common P := by
  rw [← ha.2]
  exact Iff.rfl

theorem cover_iff (ha : a ∈ typical P) :
    Arrow a b ↔ b ∈ common P ∧ ∀ c ∈ common P, ¬ b < c := by
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨(common_iff ha).mp h,fun c hc hbc ↦ h' hbc ((common_iff ha).mpr hc)⟩
  rintro ⟨h,h'⟩
  exact ⟨(common_iff ha).mpr h,fun _ hbc hca ↦ h' _ ((common_iff ha).mp hca) hbc⟩

theorem no_above (ha : a ∈ typical P) (b : P) : ¬ a < b :=
  isMax_iff_forall_not_lt.mp ha.1 b

theorem finite_exceptions {F : Set P} (hf : F.Finite) (ht : ∀ a ∉ F, IsMax a)
    (hc : ∀ b : P, (Set.Ioi b).Finite ∨ ((Set.Ioi b)ᶜ).Finite) :
    (exceptional P).Finite := by
  classical
  let E := fun b : P ↦ if (Set.Ioi b).Finite then Set.Ioi b else (Set.Ioi b)ᶜ
  have he (b : P) : (E b).Finite := by
    unfold E
    split
    · assumption
    exact (hc b).resolve_left (by assumption)
  apply (hf.union (hf.biUnion (fun b _ ↦ he b))).subset
  intro a ha
  by_contra hh
  have hx := ht a (fun h ↦ hh (.inl h))
  apply ha
  refine ⟨hx,Set.ext fun b ↦ ?_⟩
  have hb (hl : b < a) : b ∈ F :=
    by_contra fun hn ↦ isMax_iff_forall_not_lt.mp (ht b hn) a hl
  constructor
  · intro hl hs
    apply hh
    refine .inr (Set.mem_iUnion₂.mpr ⟨b,hb hl,?_⟩)
    rwa [show E b = _ from if_pos hs]
  intro hi
  by_contra hl
  obtain ⟨y,hy⟩ := Set.Infinite.nonempty hi
  have hb' : b ∈ F := by_contra fun hn ↦ isMax_iff_forall_not_lt.mp (ht b hn) y hy
  apply hh
  refine .inr (Set.mem_iUnion₂.mpr ⟨b,hb',?_⟩)
  rwa [show E b = _ from if_neg hi]

end FiniteHilbert.CofiniteDiagram
