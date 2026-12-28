import FiniteHilbert.ConstructibleDescent
import FiniteHilbert.CoordinatePlanes

/-!
# A countable field of coefficients inside the given base

Only finitely many constants from k are needed for a fixed Boolean
description. This allows countable-cover arguments even over a large k.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι : Type} {k L : Subfield ℂ} {S T : Set (ι → ℂ)}

theorem DefinedOver.constants (h : DefinedOver k S) :
    ∃ B : Set ℂ, B.Finite ∧ B ⊆ k ∧ Stable ⊥ B S := by
  induction h with
  | eqn p =>
    let B := k.subtype '' (p.coeffs : Set k)
    refine ⟨B,p.coeffs.finite_toSet.image _,?_,?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact a.property
    intro σ hσ x hx
    have he : map σ.toRingHom (map k.subtype p) = map k.subtype p := by
      ext i
      rw [coeff_map,coeff_map]
      by_cases hi : p.coeff i = 0
      · rw [hi,map_zero,map_zero]
      exact hσ.2 _ ⟨_,coeff_mem_coeffs i hi,rfl⟩
    change aeval x p = 0 at hx
    change aeval (σ ∘ x) p = 0
    rw [← eval_over] at hx ⊢
    have hz := eval₂_comp σ.toRingHom x (map k.subtype p)
    rw [← eval_map,he,hx,map_zero] at hz
    exact hz.symm
  | univ => exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun _ _ _ _ ↦ trivial⟩
  | inter _ _ hu hv =>
    obtain ⟨B,hb,hl,h⟩ := hu
    obtain ⟨C,hc,hm,g⟩ := hv
    exact ⟨_,hb.union hc,Set.union_subset hl hm,fun σ hσ x hx ↦
      ⟨h σ (hσ.mono Set.subset_union_left) x hx.1,g σ (hσ.mono Set.subset_union_right) x hx.2⟩⟩
  | union _ _ hu hv =>
    obtain ⟨B,hb,hl,h⟩ := hu
    obtain ⟨C,hc,hm,g⟩ := hv
    exact ⟨_,hb.union hc,Set.union_subset hl hm,fun σ hσ x ↦ Or.imp
      (h σ (hσ.mono Set.subset_union_left) x) (g σ (hσ.mono Set.subset_union_right) x)⟩
  | compl _ hu =>
    obtain ⟨B,hb,hl,h⟩ := hu
    exact ⟨B,hb,hl,fun _ hσ _ hx hy ↦ hx ((h.iff hσ).mp hy)⟩

theorem DefinedOver.small_base (h : DefinedOver k S) :
    ∃ L : Subfield ℂ, L ≤ k ∧ Countable L ∧ Stable L ∅ S := by
  letI := prime_countable
  obtain ⟨B,hb,hl,h⟩ := h.constants
  let F := fieldOf ⊥ B
  have hf : Countable ↥(k ⊓ F : Subfield ℂ) :=
    ((field_countable ⊥ hb.countable).mono (fun _ hx ↦ hx.2 :
      ((k ⊓ F : Subfield ℂ) : Set ℂ) ⊆ (F : Set ℂ))).to_subtype
  refine ⟨k ⊓ F,inf_le_left,hf,fun σ hσ ↦ h σ ?_⟩
  exact ⟨fun z hz ↦ hσ.1 z ((show (⊥ : Subfield ℂ) ≤ k ⊓ F from bot_le) hz),fun z hz ↦ hσ.1 z ⟨hl hz,subset_fieldOf _ _ hz⟩⟩

theorem DefinedOver.mono [Fintype ι] (h : DefinedOver k S) (hl : k ≤ L) :
    DefinedOver L S :=
  Stable.defined (fun σ hσ ↦ h.stable σ ⟨fun z hz ↦ hσ.1 z (hl hz),hσ.2⟩) h.constructible

end FiniteHilbert.Parameters
