import FiniteHilbert.CofiniteDiagram
import Mathlib.Logic.Equiv.Sum
import Mathlib.Order.Interval.Set.OrderIso

/-!
# Isomorphisms of a poset with a repeated maximal vertex

Restriction remembers exactly an arbitrary bijection of typical vertices and
an isomorphism of the exceptional subposets preserving the common lower set.
-/
noncomputable section
namespace FiniteHilbert.CofiniteDiagram

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]
variable {a b : P}

theorem common_map (e : P ≃o Q) (a : P) : e a ∈ common Q ↔ a ∈ common P := by
  change (Set.Ioi (e a)).Infinite ↔ _
  rw [← e.image_Ioi]
  exact Set.infinite_image_iff e.injective.injOn

theorem typical_map (e : P ≃o Q) (a : P) : e a ∈ typical Q ↔ a ∈ typical P := by
  change IsMax (e a) ∧ Set.Iio (e a) = common Q ↔ IsMax a ∧ Set.Iio a = common P
  rw [e.isMax_apply]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ Set.ext fun b ↦ ?_,fun h ↦ Set.ext fun b ↦ ?_⟩
  · rw [← common_map e,← h]
    exact e.lt_iff_lt.symm
  obtain ⟨b,rfl⟩ := e.surjective b
  rw [common_map,← h]
  exact e.lt_iff_lt

/-- Isomorphisms of the marked exceptional subposets. -/
def Marked (P Q : Type*) [PartialOrder P] [PartialOrder Q] :=
  {e : exceptional P ≃o exceptional Q // ∀ x, x.val ∈ common P ↔ (e x).val ∈ common Q}

def restrict (e : P ≃o Q) : (typical P ≃ typical Q) × Marked P Q :=
  (Equiv.subtypeEquiv e.toEquiv (fun x ↦ (typical_map e x).symm),
    ⟨{ toEquiv := Equiv.subtypeEquiv e.toEquiv (fun x ↦ (typical_map e x).symm.not)
       map_rel_iff' := by
         intro a b
         exact e.le_iff_le (x := a.val) (y := b.val) },
     fun x ↦ (common_map e x.val).symm⟩)

variable (t : typical P ≃ typical Q) (f : Marked P Q)

private def glue : P ≃ Q := by
  classical
  exact (Equiv.sumCompl (· ∈ typical P)).symm.trans
    ((Equiv.sumCongr t f.val.toEquiv).trans (Equiv.sumCompl (· ∈ typical Q)))

private theorem glue_typical (ha : a ∈ typical P) :
    glue t f a = (t ⟨a,ha⟩).val := by
  classical
  have he : (Equiv.sumCompl (· ∈ typical P)).symm a = .inl ⟨a,ha⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [glue,Equiv.trans_apply,he]
  rfl

private theorem glue_exceptional (ha : a ∈ exceptional P) :
    glue t f a = (f.val ⟨a,ha⟩).val := by
  classical
  have he : (Equiv.sumCompl (· ∈ typical P)).symm a = .inr ⟨a,ha⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  simp only [glue,Equiv.trans_apply,he]
  rfl

private theorem glue_lt : glue t f a < glue t f b ↔ a < b := by
  by_cases ha : a ∈ typical P
  · rw [glue_typical t f ha]
    exact iff_of_false (no_above (t ⟨a,ha⟩).property _) (no_above ha b)
  rw [glue_exceptional t f ha]
  by_cases hb : b ∈ typical P
  · rw [glue_typical t f hb,common_iff (t ⟨b,hb⟩).property,common_iff hb]
    exact (f.property ⟨a,ha⟩).symm
  rw [glue_exceptional t f hb]
  exact f.val.lt_iff_lt (x := ⟨a,ha⟩) (y := ⟨b,hb⟩)

def extend : P ≃o Q where
  toEquiv := glue t f
  map_rel_iff' := by
    intro a b
    rw [le_iff_lt_or_eq,glue_lt,(glue t f).injective.eq_iff,le_iff_lt_or_eq]

theorem extend_typical (ha : a ∈ typical P) :
    extend t f a = (t ⟨a,ha⟩).val := glue_typical t f ha

theorem extend_exceptional (ha : a ∈ exceptional P) :
    extend t f a = (f.val ⟨a,ha⟩).val := glue_exceptional t f ha

/-- Classification of all isomorphisms, including all automorphisms. -/
def allIsos : (P ≃o Q) ≃ (typical P ≃ typical Q) × Marked P Q where
  toFun := restrict
  invFun d := extend d.1 d.2
  left_inv e := by
    ext a
    by_cases ha : a ∈ typical P
    · exact extend_typical _ _ ha
    exact extend_exceptional _ _ ha
  right_inv d := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext a
      exact extend_typical _ _ a.property
    ext a
    exact extend_exceptional _ _ a.property

theorem classification (g : typical P ≃ typical Q) :
    Nonempty (P ≃o Q) ↔ Nonempty (Marked P Q) :=
  ⟨fun ⟨e⟩ ↦ ⟨(restrict e).2⟩,fun ⟨f⟩ ↦ ⟨extend g f⟩⟩

end FiniteHilbert.CofiniteDiagram
