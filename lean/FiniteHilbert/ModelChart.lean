import FiniteHilbert.OrderedChange
import FiniteHilbert.BinaryFormCriterion
import FiniteHilbert.BinaryCoefficientField
import FiniteHilbert.MomentMonic

/-! An unmarked model can always be put in an affine chart with
coefficients in the ground field, even when the list has repeated points. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

open Moments Polynomial

theorem chart_iff (hd : 2 ≤ d) (u : Vec d) (L : Subfield ℂ) :
    HasForm L ((relationDiagram hd).map u) ↔ ∃ v ∈ images u, coefficientField L v = L := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (relation_form_iff hd L _).mp h
    obtain ⟨w,hw,he,_⟩ := read_monic hd L.subtype b
    obtain ⟨π,hπ⟩ := ((relationDiagram hd).same _ _).mp (hb.symm.trans he)
    refine ⟨_,hπ,le_antisymm ?_ (base_le_coefficientField _ _)⟩
    apply IntermediateField.adjoin_le_subfield _ _ (by rintro _ ⟨z,rfl⟩; exact z.property)
    rintro _ ⟨n,rfl⟩
    change (LongScalar.split ((-(-w)) ∘ π)).coeff n ∈ L
    rw [neg_neg,LongScalar.split_perm]
    by_cases hn : n ≤ d
    · have hx := hw.coeff (d-n) (Nat.sub_le _ _)
      rw [reversed _ (Nat.sub_le _ _),Nat.sub_sub_self hn] at hx
      rw [← hx]
      exact (monicSystem d b |>.coeff (d-n)).property
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LongScalar.split_degree]; omega)]
    exact L.zero_mem
  rintro ⟨v,hv,he⟩
  have ha := (coefficientField_forms hd L v).1
  rw [he] at ha
  rwa [((relationDiagram hd).same _ _).mpr ⟨Equiv.refl _,hv⟩]

end FiniteHilbert.BinaryForms.Ordered
