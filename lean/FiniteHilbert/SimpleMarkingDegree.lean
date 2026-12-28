import FiniteHilbert.MaximalMarks
import FiniteHilbert.IndependentSimple

/-! For transitive simple support with all marks distinct the equation is irreducible. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Moments Descent Polynomial
variable {t m n : ℕ}


theorem MaximalMarks.simple (h : MaximalMarks k u) (hs : 5 ≤ d)
    (hi : Function.Injective u) :
    let hd : 2 ≤ d := by omega
    markingDegree k u = d ∧ ¬ HasMark k u ∧
      ∀ t, Separates u t → Irreducible (markedOver (h.moduli hd).le t (fun _ ↦ True)) ∧
        ∀ i, (minpoly k (sample u t i)).natDegree = d := by
  let hd : 2 ≤ d := by omega
  have hr := simple_support hi
  have hp : ¬ PairedOrSmall u := by
    rintro (h₁ | h₂)
    · omega
    · have := h₂.1
      omega
  have hw (i) : weightBound u (mult u i) = d := by
    rw [weightBound,if_neg hp]
    exact simple_marks hi i
  have he : markingDegree k u = d := by
    apply IsLeast.csInf_eq
    apply (h.optimal hd _).mpr
    refine ⟨⟨⟨0,by omega⟩,trivial,hw _⟩,?_⟩
    rintro _ ⟨i,_,rfl⟩
    exact (hw i).ge
  refine ⟨he,?_,fun t ht ↦ ⟨?_,fun i ↦ ?_⟩⟩
  · rw [← markingDegree_one (h.moduli hd).le,he]
    omega
  · apply (marked_irreducible ht _ _).mpr
    let i : Fin d := ⟨0,by omega⟩
    refine ⟨i,trivial,fun j _ ↦ ?_⟩
    rw [h.orbit hd]
    exact Marked.mem_vectors.mpr ⟨j,(simple_mult hi j).trans (simple_mult hi i).symm,rfl⟩
  rw [h.degree hd ht,h.full,hw]

end FiniteHilbert.BinaryForms
