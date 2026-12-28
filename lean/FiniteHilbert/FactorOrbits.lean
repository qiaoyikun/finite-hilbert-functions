import FiniteHilbert.ParameterFactors
import FiniteHilbert.CommonFibres

/-!
# Counting the conjugacy orbits at top rank by irreducible factors
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m) (k : Subfield ℂ) (u : Fin m → ℂ)

/-- The degree and the individual membership test are compatible
with the same bijection, including at exceptional parameter values. -/
theorem factor_orbits :
    ∃ e : factors (p.equationOver k u) ≃ (classOrbit k '' p.fibre u),
      ∀ Q, Q.val.natDegree = ((e Q).val ∩ p.fibre u).ncard ∧
        ∀ a ∈ p.fibre u, p.factor k u a = Q.val ↔ a ∈ (e Q).val := by
  obtain ⟨e,h⟩ := common_fibres (g := classOrbit k) (p.factor_image k u)
    (fun _ ha _ hb ↦ p.factor_iff k u ha hb)
  refine ⟨e,fun Q ↦ ?_⟩
  obtain ⟨a,ha,hf,ho⟩ := h Q
  rw [← hf,← ho]
  refine ⟨p.factor_degree k u ha,fun b hb ↦ ?_⟩
  rw [eq_comm,p.factor_iff k u ha hb,classOrbit_eq_iff]

theorem factor_count :
    (factors (p.equationOver k u)).ncard = (classOrbit k '' p.fibre u).ncard := by
  obtain ⟨e,_⟩ := p.factor_orbits k u
  exact Nat.card_congr e

theorem top_factors (hu : AlgebraicIndependent k u) :
    (factors (p.equationOver k u)).ncard = (orbitsAt k H m).ncard := by
  rw [p.factor_count,(p.project_respects k).top_orbits p.finite hu]
  rfl

theorem irreducible_iff (hu : AlgebraicIndependent k u) :
    Irreducible (p.equationOver k u) ↔ (orbitsAt k H m).ncard = 1 := by
  rw [irreducible_iff_one_factor (p.equationOver_monic k u) (p.equationOver_separable k u),
    p.top_factors k u hu]

theorem has_root_iff (hu : AlgebraicIndependent k u) :
    (∃ t, (p.polynomial u).eval t = 0) ↔ ModalityExactly H m := by
  rw [← (p.project_respects k).generic_nonempty p.finite hu]
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨a,ha,_⟩ := (p.roots u t).mp ht
    exact ⟨a,ha⟩
  rintro ⟨a,ha⟩
  exact ⟨_,(p.roots u _).mpr ⟨a,ha,rfl⟩⟩

end FiniteHilbert.Parameters.LinearParameters
