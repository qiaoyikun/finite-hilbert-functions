import FiniteHilbert.UnmarkedDegree
import FiniteHilbert.SimpleGalois
import FiniteHilbert.MarkingMinimum

/-! Costs for zero, one and all markings of a simple independent divisor.
Only the first depends on the parity of the degree. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
open Moments

theorem simple_bound (hu : Function.Injective u) (hs : 5 ≤ d) :
    unmarkedBound u = if Even d then 2 else 1 := by
  have he : EvenWeights u ↔ Even d := by
    constructor
    · intro h
      let i : Fin d := ⟨0,by omega⟩
      rw [← simple_marks hu i]
      exact h _
    intro h m
    by_cases hm : m = 1
    · let i : Fin d := ⟨0,by omega⟩
      rw [weightCount,hm,← simple_mult hu i,simple_marks hu i]
      exact h
    simp [weightCount,Marked.marks,simple_mult hu,Ne.symm hm]
  simp [unmarkedBound,simple_support hu,hs,he]

theorem simple_degrees (hd : 2 ≤ d) (hs : 5 ≤ d)
    (hu : AlgebraicIndependent k u) (hk : k ≤ realBase) :
    let M := moduliField k ((relationDiagram hd).map u)
    let n := if Even d then 2 else 1
    IsLeast (formDegrees M ((relationDiagram hd).map u)) n ∧
      IsLeast (formDegrees M ((outputDiagram hd).map u)) n ∧
      markingDegree M u = d ∧ ∀ t, Separates u t →
        Module.finrank M (markField M u t (fun _ ↦ True)) = d.factorial := by
  let M := moduliField k ((relationDiagram hd).map u)
  have hL : moduliField k ((relationDiagram hd).map u) ≤ M := le_rfl
  have hK : M ≤ coefficientField k u := moduli_le_coefficients hd k u
  have hm := minimum hd hu.coe_range hk
  rw [simple_bound hu.injective hs] at hm
  exact ⟨hm.1,hm.2,(simple_cost hu hs hL hK).csInf_eq,
    fun _ ht ↦ simple_splitting_degree ht hs hu hL hK⟩

end FiniteHilbert.BinaryForms.Ordered
