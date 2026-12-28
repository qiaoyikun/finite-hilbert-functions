import FiniteHilbert.ComplexIsotropicLine
import FiniteHilbert.SimilarityRanks

/-! A multiple generalized eigenspace forces an isotropic eigenvector. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Kronecker

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {j : ℕ} {D : End ℂ U}

theorem ker_to_line (B : U →ₗ[ℂ] Dual ℂ U) (hs : ∀ x y, B x y = B y x)
    (ha : ∀ x y, B (D x) y = B x (D y)) (hd : 2 ≤ finrank ℂ (ker (D^j))) :
    ∃ x : U, x ≠ 0 ∧ D x = 0 ∧ B x x = 0 := by
  by_cases hi : ∃ x, D x ≠ 0 ∧ D (D x) = 0
  · obtain ⟨x,hx,he⟩ := hi
    exact ⟨D x,hx,he,by rw [ha,he,map_zero]⟩
  have hk (i : ℕ) : ker (D^i) ≤ ker D := by
    induction i with
    | zero =>
      intro x hx
      rw [LinearMap.mem_ker,pow_zero,End.one_apply] at hx
      rw [hx]
      exact Submodule.zero_mem _
    | succ i ih =>
      intro x hx
      rw [LinearMap.mem_ker,pow_succ,End.mul_apply] at hx
      exact show D x = 0 from Classical.byContradiction fun hn ↦ hi ⟨x,hn,ih hx⟩
  let K := ker D
  let b := B.compl₁₂ K.subtype K.subtype
  obtain ⟨x,hx,he⟩ := isotropic_line b (fun x y ↦ hs x.val y.val)
    (hd.trans (Submodule.finrank_mono (hk j)))
  exact ⟨x.val,fun h ↦ hx (Subtype.ext h),x.property,he⟩

end FiniteHilbert.Segre.Kronecker
