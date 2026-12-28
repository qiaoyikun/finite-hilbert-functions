import FiniteHilbert.LongScalarConjugation
import FiniteHilbert.LongScalarRatios
import FiniteHilbert.ParameterRecovery

/-! The exact field and number of parameters of an affine root configuration. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial
open FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u : Vec r} {v : Vec l}

variable (hd : 2 ≤ d) (hl : d < e) (hr : r ≤ d-2)
  (k : Subfield ℂ) (u : Vec r)

include hr

theorem fixed_by_ratios (σ : ℂ ≃+* ℂ) (hσ : Fixes k (ratios u) σ) :
    twistOrder σ _ (algebra hd hl.le u) = algebra hd hl.le u := by
  by_cases hc : ∀ i j, u i = u j
  · rw [algebra_constant hd hl hr hc,twist_algebra]
    have h : σ ∘ (0 : Vec r) = 0 := funext fun _ ↦ map_zero _
    rw [h]
  push_neg at hc
  obtain ⟨i,j,hij⟩ := hc
  rw [algebra_chart hd hl hr hij,twist_algebra]
  have h : σ ∘ chart u j i = chart u j i :=
    funext fun a ↦ hσ.2 _ (chart_mem u a j i)
  rw [h]

theorem permutes_ratios (σ : ℂ ≃+* ℂ)
    (h : twistOrder σ _ (algebra hd hl.le u) = algebra hd hl.le u) :
    ∀ z ∈ ratios u, σ z ∈ ratios u := by
  rw [twist_algebra] at h
  obtain ⟨τ,w,ρ,hw,hρ⟩ := (algebra_eq hd hl hr).mp h
  rintro _ ⟨⟨j,l,i⟩,rfl⟩
  change σ (chart u j l i) ∈ ratios u
  rw [← chart_natural,← chart_relabel hw hρ]
  exact chart_mem _ _ _ _

theorem parameters :
    classField k (algebra hd hl.le u) = fieldOf k (ratios u) ∧
    count k (algebra hd hl.le u) = trSize k (ratios u) :=
  recover_coordinates (ratios_finite u) (fixed_by_ratios hd hl hr k u)
    (fun σ _ ↦ permutes_ratios hd hl hr u σ)

theorem normalized_parameters (h0 : 0 ∈ Set.range u) (h1 : 1 ∈ Set.range u) :
    classField k (algebra hd hl.le u) = fieldOf k (Set.range u) ∧
    count k (algebra hd hl.le u) = trSize k (Set.range u) := by
  obtain ⟨i,hi⟩ := h0
  obtain ⟨j,hj⟩ := h1
  have he : classField k (algebra hd hl.le u) = fieldOf k (Set.range u) := by
    rw [(parameters hd hl hr k u).1]
    apply le_antisymm
    · apply fieldOf_le_closed (base_le _ _)
      have hm (i) : u i ∈ fieldOf k (Set.range u) := subset_fieldOf _ _ (Set.mem_range_self i)
      rintro _ ⟨⟨a,b,c⟩,rfl⟩
      exact div_mem (sub_mem (hm c) (hm a)) (sub_mem (hm b) (hm a))
    apply fieldOf_le_closed (base_le _ _)
    rintro _ ⟨l,rfl⟩
    apply subset_fieldOf
    simpa [chart,hi,hj] using chart_mem u l i j
  exact ⟨he,count_of_coordinates (Set.finite_range _) he⟩

end FiniteHilbert.LongScalar
