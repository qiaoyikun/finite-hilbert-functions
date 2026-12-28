import FiniteHilbert.Rectangular

/-! Move vectors into prescribed large subspaces of polynomially varying kernels. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {Ω ι κ U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] {a : Ω → ι → ℂ} {d : ℕ}

theorem onto_range_coordinates (f : U →ₗ[ℂ] V) :
    ∃ g : V →ₗ[ℂ] Vec (finrank ℂ (LinearMap.range f)), Function.Surjective (g.comp f) := by
  let B := (finBasis ℂ (LinearMap.range f)).equivFun
  obtain ⟨r,hr⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  refine ⟨B.toLinearMap.comp r,fun y ↦ ?_⟩
  obtain ⟨u,hu⟩ := range_eq_top.mp f.range_rangeRestrict (B.symm y)
  have h : r (f u) = f.rangeRestrict u := LinearMap.congr_fun hr (f.rangeRestrict u)
  refine ⟨u,?_⟩
  change B (r (f u)) = y
  rw [h,hu,B.apply_symm_apply]

theorem move_kernel_bound (F : Ω → U →ₗ[ℂ] V)
    (hf : ∀ u (l : Dual ℂ V), PolyOn a (fun z ↦ l (F z u))) (c : Ω) :
    ∃ Q : Ω → U → U, (∀ v (l : Dual ℂ U), PolyOn a (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ ker (F c), Q c v = v) ∧
      ∀ z (W : Submodule ℂ U), W ≤ ker (F z) → finrank ℂ (ker (F c)) ≤ finrank ℂ W →
        ∀ v, Q z v ∈ W := by
  obtain ⟨g,hg⟩ := onto_range_coordinates (F c)
  obtain ⟨Q,hQ,h0,he⟩ := move_surjective_kernel (x := a) (fun z ↦ g.comp (F z))
    (fun v i ↦ hf v ((LinearMap.proj i).comp g)) c hg
  refine ⟨Q,hQ,fun v hv ↦ h0 v (ker_le_ker_comp _ _ hv),fun z W hw hd v ↦ ?_⟩
  rcases he z with hz | ⟨hz,hq⟩
  · rw [hz]
    exact W.zero_mem
  have h := (g.comp (F z)).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hz,finrank_top] at h
  simp only [Vec,finrank_pi,Fintype.card_fin] at h
  rw [Submodule.eq_of_le_of_finrank_le (hw.trans (ker_le_ker_comp _ g))
    (by have := (F c).finrank_range_add_finrank_ker; omega)]
  exact hq v

end FiniteHilbert.Segre.Kronecker
