import FiniteHilbert.DiagonalRelations

/-!
# A binary cubic pencil with three-dimensional projective orbit

Take the two relations x³ − y³ and x²y. Four evaluations check
independence in the ambient space and in the quotient.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.CubicPair

abbrev H : HF := [1,2,3,2]
abbrev x : Trunc H := truncVar H (0 : Fin 2)
abbrev y : Trunc H := truncVar H (1 : Fin 2)

def term (i j : Fin 2) : W H := variedPower (H := H) (by decide) i (basisVector j)

theorem term_value (v : Vec 2) (i j : Fin 2) :
    sample (H := H) v (term i j) = v i ^ 2 * v j := by
  rw [term,sample_varied,SymSq.dual_basis]
  rfl

theorem term_val (i j : Fin 2) :
    (term i j).val = truncVar H i ^ 2 * truncVar H j := by
  change truncVar H i ^ 2 * lin H (basisVector j) = _
  rw [lin_basis]

def first := term 0 0 - term 1 1
def second := term 0 1

theorem independent {a b c d : ℂ}
    (he : a • first + b • second = c • term 0 0 + d • term 1 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h (u v : ℂ) : a * (u^2*u-v^2*v) + b*(u^2*v) = c*(u^2*u) + d*(v^2*u) := by
    letI : AddGroup (W H) := (W H).addCommGroup.toAddGroup
    have e := congrArg (sample (H := H) (![u,v] : Vec 2)) he
    simp only [first,second,map_add,map_sub,map_smul,term_value,smul_eq_mul] at e
    exact e
  have h1 := h 1 0
  have h2 := h 0 1
  have h3 := h 1 1
  have h4 := h 1 (-1)
  norm_num at h1 h2 h3 h4
  exact ⟨h2,by linear_combination (h3 - h4) / 2 + h2,
    by linear_combination -h1 + h2,by linear_combination h1 - (h3+h4)/2⟩

def relations : Submodule ℂ (W H) := Submodule.span ℂ {first,second}

theorem dimension : finrank ℂ relations = 2 := by
  have hi : LinearIndependent ℂ (![first,second] : Fin 2 → W H) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    rw [Fin.sum_univ_two] at ha
    letI : AddZeroClass (W H) := (W H).addCommGroup.toAddZeroClass
    have hx := independent (a := a 0) (b := a 1) (c := 0) (d := 0) (by
      simp only [zero_smul,add_zero]
      exact ha)
    fin_cases i
    · exact hx.1
    exact hx.2.1
  have he : Set.range (![first,second] : Fin 2 → W H) = {first,second} := by
    simp only [Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union]
  rw [relations,← he,finrank_span_eq_card hi,Fintype.card_fin]

theorem quotient_independent {a b : ℂ}
    (he : a • term 0 0 + b • term 1 0 ∈ relations) : a = 0 ∧ b = 0 := by
  obtain ⟨u,v,h⟩ := Submodule.mem_span_pair.mp he
  exact (independent h).2.2

end FiniteHilbert.Terminal.CubicPair
