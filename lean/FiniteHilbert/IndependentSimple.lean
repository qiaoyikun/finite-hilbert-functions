import FiniteHilbert.IndependentOptimum

/-! For a list without repetitions the unique nonconstant factor is the full equation. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments Polynomial
variable {hd : 2 ≤ d} {t : ℕ} {L : Subfield ℂ}

theorem simple_support (hu : Function.Injective u) : distinct u = d := by
  rw [distinct,support,Finset.card_image_of_injective _ hu,Finset.card_univ,Fintype.card_fin]

theorem simple_mult (hu : Function.Injective u) (i : Fin d) : mult u i = 1 := by
  simp [mult,block,hu.eq_iff,Finset.filter_eq']

theorem simple_marks (hu : Function.Injective u) (i : Fin d) :
    (Marked.marks u (· = mult u i)).card = d := by
  simpa [Marked.marks,simple_mult hu,distinct,support] using simple_support hu

variable (hu : AlgebraicIndependent k u) (hs : 5 ≤ d)
  (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hK : L ≤ coefficientField k u)

include hu hs hL hK

theorem simple_degree (ht : Separates u t) (i : Fin d) :
    (minpoly L (sample u t i)).natDegree = d := by
  have h : IndependentSupport k u := hu.coe_range
  have hr := simple_support hu.injective
  rw [h.degree hL hK ht,h.mark_count (by omega),simple_marks hu.injective]

theorem simple_cost : IsLeast (markDegrees L u (fun _ ↦ True)) d := by
  have h : IndependentSupport k u := hu.coe_range
  have hr := simple_support hu.injective
  rw [h.best_large hL hK (by omega)]
  simp only [simple_marks hu.injective]
  refine ⟨⟨⟨0,by omega⟩,trivial,rfl⟩,?_⟩
  rintro _ ⟨_,_,rfl⟩
  exact le_rfl

theorem simple_obstruction (i : Fin d) :
    ¬ Set.range (Marked.vector u i) ⊆ (L : Set ℂ) := by
  have h : IndependentSupport k u := hu.coe_range
  have hr := simple_support hu.injective
  rw [h.rational_large hL hK (by omega),simple_marks hu.injective]
  omega

theorem simple_irreducible (ht : Separates u t) :
    Irreducible (markedOver hL t (fun _ ↦ True)) := by
  have h : IndependentSupport k u := hu.coe_range
  let i : Fin d := ⟨0,by omega⟩
  rw [marked_irreducible ht]
  refine ⟨i,trivial,fun j _ ↦ ?_⟩
  rw [h.orbit hL hK]
  exact Marked.mem_vectors.mpr ⟨j,(simple_mult hu.injective j).trans
    (simple_mult hu.injective i).symm,rfl⟩

end FiniteHilbert.BinaryForms
