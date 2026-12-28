import FiniteHilbert.FiveRead

/-! The parameter test recognizes precisely the moving classes, with the correct parameter. -/
open HilbertModality hiding X
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {K : Type*} [Field K] [DecidableEq K] {φ : K →+* ℂ}
variable {e : ℕ} (he : 5 < e) {a : ℕ → K} {p : ℂ[X]}


omit [DecidableEq K] in
theorem degree_of_R (h : Reads φ 3 a p) {t : Option ℂ}
    (heq : atPolynomial (d := 5) (by decide) he.le p = R he t) : a 3 ≠ 0 := by
  obtain ⟨u,_,hu⟩ := rep he t
  rw [hu] at heq
  have hp : p ≠ 0 := by
    intro hz
    rw [hz] at heq
    exact algebra_ne _ he (by decide) u heq.symm
  obtain ⟨v,_,hv,_⟩ := centers_class (d := 5) (by decide) he h hp
  exact (cubic_degree_iff h).mpr (same_length _ he h.bound (by decide) (hv.symm.trans heq))

theorem recognize_correct (h : Reads φ 3 a p) {t : Option ℂ} :
    (recognize a).map (Option.map φ) = some t ↔
      atPolynomial (d := 5) (by decide) he.le p = R he t := by
  by_cases h3 : a 3 = 0
  · rw [recognize,if_pos h3]
    exact ⟨nofun,fun heq ↦ (degree_of_R he h heq h3).elim⟩
  rw [centered_cubic he h h3]
  unfold recognize
  rw [if_neg h3]
  generalize centeredCoeff 3 a 2 = x
  generalize centeredCoeff 3 a 3 = y
  by_cases h0 : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := h0
    obtain ⟨u,hu,heq⟩ := rep he t
    rw [heq,map_zero]
    have hn : algebra (d := 5) (by decide) he.le u ≠ monoClass (d := 5) (by decide) he.le 3 :=
      fun h ↦ hu ((mono_eq _ he (by decide) (by decide)).mp h).2
    rw [mono_polynomial] at hn
    simp [cubic,hn.symm]
  have hn : φ x ≠ 0 ∨ φ y ≠ 0 := by
    simp only [map_ne_zero_iff φ φ.injective]
    exact not_and_or.mp h0
  have hf : atPolynomial (d := 5) (by decide) he.le (cubic (φ x) (φ y)) =
      R he (parameter (φ x) (φ y)) :=
    (atPolynomial_eq _ he (cubic_degree _ _).le (form_degree _).le).mpr (normal_form hn)
  simp only [if_neg h0,Option.map_some,parameter_map,hf,R_inj,Option.some.injEq]

end FiniteHilbert.LongScalar.Five
