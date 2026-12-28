import FiniteHilbert.AffinePencilFibers

/-! The diagonal product is affine-linear on the entire parameter line. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

theorem family_mem (x : ℂ) : family x ∈ X [1,4,2] := by
  by_cases h : Good x
  · obtain ⟨t,_,ht⟩ := chart_value h
    exact lawOrbit_subset_X (rep (generic t)).property (family_iff.mpr ht)
  exact lawOrbit_subset_X (rep (discrete 3)).property (bad_class h)

theorem tensor_affine (x : ℂ) (v z : Vec 4) :
    tensor (Diagonal.pencil (slopes x)) v z =
      tensor (Diagonal.pencil (slopes 0)) v z +
      x • (tensor (Diagonal.pencil (slopes 1)) v z -
        tensor (Diagonal.pencil (slopes 0)) v z) := by
  simp only [Diagonal.tensor_eq]
  funext i
  fin_cases i <;> simp [dotProduct,Fin.sum_univ_succ,slopes]
  ring

theorem family_apply (x : ℂ) (v z : Vec 6) :
    family x v z = family 0 v z + x • (family 1 v z - family 0 v z) := by
  unfold family
  rw [law_apply,law_apply,law_apply,← tensor_apply,← tensor_apply,← tensor_apply,tensor_affine]
  simp only [map_add,map_sub,map_smul]

open MvPolynomial in
theorem family_poly (c : LawIndex 6) :
    ∃ p : Poly 1, ∀ z : Vec 1, lawCoordinates (family (z 0)) c = eval z p := by
  refine ⟨C (lawCoordinates (family 0) c) + MvPolynomial.X 0 *
    C (lawCoordinates (family 1) c - lawCoordinates (family 0) c),fun z ↦ ?_⟩
  obtain ⟨i,j,k⟩ := c
  simp only [map_add,map_mul,eval_C,eval_X,lawCoordinates]
  rw [family_apply]
  rfl

end FiniteHilbert.Segre.Four.Chart
