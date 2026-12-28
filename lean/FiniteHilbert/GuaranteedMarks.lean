import FiniteHilbert.WorstMark

/-! The criterion applies simultaneously at the field of moduli and the coefficient field. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Moments

variable (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) (hk : Available k (distinct u))
include hk

theorem moduli_mark_iff :
    (∀ v, SameProfile u v → HasMark (moduliField k ((relationDiagram hd).map v)) v) ↔
      distinct u ≤ 4 ∨ ∃ m, weightCount u m = 1 :=
  guaranteed_mark hd k u hk _ (fun _ ↦ le_rfl) (moduli_le_coefficients hd k)

include hd in
theorem coefficient_mark_iff :
    (∀ v, SameProfile u v → HasMark (coefficientField k v) v) ↔
      distinct u ≤ 4 ∨ ∃ m, weightCount u m = 1 :=
  guaranteed_mark hd k u hk _ (moduli_le_coefficients hd k) (fun _ ↦ le_rfl)

theorem profile_extremum :
    ∃ v, SameBlocks u v ∧ IndependentSupport k v ∧
      let M := moduliField k ((relationDiagram hd).map v)
      let K := coefficientField k v
      HasForm K ((relationDiagram hd).map v) ∧ HasForm K ((outputDiagram hd).map v) ∧
      M ≤ K ∧ ∀ L : Subfield ℂ, M ≤ L → L ≤ K → markingDegree L v = profileBound u := by
  obtain ⟨v,hv,hi⟩ := independent_blocks hk
  obtain ⟨ha,hb⟩ := coefficientField_forms hd k v
  exact ⟨v,hv,hi,ha,hb,moduli_le_coefficients hd k v,
    fun _ hL hK ↦ (hi.attains hL hK).trans hv.profile.bound.symm⟩

theorem unmarked_example (hs : 5 ≤ distinct u) (hm : ∀ m, weightCount u m ≠ 1) :
    ∃ v, SameBlocks u v ∧
      let K := coefficientField k v
      HasForm K ((relationDiagram hd).map v) ∧ HasForm K ((outputDiagram hd).map v) ∧
      ¬ HasMark K v := by
  obtain ⟨v,hv,_,ha,hb,hK,hh⟩ := profile_extremum hd k u hk
  refine ⟨v,hv,ha,hb,?_⟩
  rw [← markingDegree_one hK,hh _ hK le_rfl,profileBound_one (by omega)]
  exact not_or.mpr ⟨by omega,not_exists.mpr hm⟩

end FiniteHilbert.BinaryForms
