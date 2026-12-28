import FiniteHilbert.SlopeFieldCriterion
import FiniteHilbert.StableRootSet
import FiniteHilbert.QuaternaryRational

/-! The complete list of least split-slope fields is given by separable cubics. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
open IntermediateField
variable {u v : Vec 4} {x y z a b c : ℂ} {t : Parameter} {k : Subfield ℂ}
  {σ : ℂ ≃+* ℂ} {S : Set ℂ} {E : IntermediateField k ℂ}

def CubicField (E : IntermediateField k ℂ) : Prop :=
  ∃ p : Polynomial k, p.Monic ∧ p.Separable ∧ p.natDegree = 3 ∧ Polynomial.IsSplittingField k E p

theorem cubic_field_iff : CubicField E ↔ TripleField E := by
  constructor
  · rintro ⟨p,_,hs,hd,hp⟩
    refine ⟨_,roots_stable p,?_,(isSplittingField_iff.mp hp).2.symm⟩
    rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
      Polynomial.card_rootSet_eq_natDegree hs (IsAlgClosed.splits_codomain _),hd]
  rintro ⟨S,hs,hc,rfl⟩
  obtain ⟨p,hm,hp,hd,he⟩ := hs.polynomial
    (Set.finite_of_ncard_ne_zero (by omega : S.ncard ≠ 0))
  exact ⟨p,hm,hp,hd.trans hc,by
    rw [← he]
    exact adjoin_rootSet_isSplittingField (IsAlgClosed.splits_codomain _)⟩

theorem cubic_classes : (classesFor E).Infinite ↔ CubicField E :=
  classes_iff.trans cubic_field_iff.symm

theorem cubic_occurs : (classesFor E).Nonempty ↔ CubicField E :=
  occurs_iff_infinite.trans cubic_classes

theorem class_form {a : Classes [1,4,2]} (h : a ∈ classesFor E) :
    Descent.HasForm k a := by
  obtain ⟨t,⟨hr,_⟩,rfl⟩ := h
  exact (moving_form k t).mpr hr

end FiniteHilbert.Segre.Four.Chart
