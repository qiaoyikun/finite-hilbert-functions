import FiniteHilbert.MinorCovariance
import FiniteHilbert.MinorPolynomial

/-! If the minors span one line, any nonzero minor recovers its binary form. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}

theorem changed_point (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      ∀ x y : ℂ, (point x y).comp w.toLinearMap = point (a*x+b*y) (c*x+d*y) := by
  refine ⟨w (basisVector 0) 0,w (basisVector 0) 1,w (basisVector 1) 0,w (basisVector 1) 1,?_,?_⟩
  · have hu := w.isUnit_det'.ne_zero
    rw [← LinearMap.det_toMatrix',Matrix.det_fin_two] at hu
    rw [mul_comm (w (basisVector 0) 1)]
    have hv (j : Fin 2) : (fun i ↦ if i = j then (1 : ℂ) else 0) = basisVector j := by
      funext i
      simp [basisVector,Pi.single_apply]
    simpa only [LinearMap.toMatrix'_apply,hv,LinearEquiv.coe_coe] using hu
  intro x y
  rw [← point_eq ((point x y).comp w.toLinearMap)]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,point_apply]
  congr 1 <;> ring

theorem generator {A : Projection n 2} {F G : Forms 2}
    (hw : width A k = 1) (hG : G ∈ system A k) (ng : G ≠ 0)
    (hF : F ∈ system A k) (nf : F ≠ 0) :
    ∃ s : ℂ, s ≠ 0 ∧ s • G = F := by
  haveI : FiniteDimensional ℂ (system A k) :=
    Module.finite_of_finrank_pos (by rw [← width,hw]; exact Nat.zero_lt_one)
  have he : Submodule.span ℂ {G} = system A k :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hG)
      ((finrank_span_singleton ng).trans hw.symm)
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (he.symm ▸ hF : F ∈ Submodule.span ℂ {G})
  exact ⟨s,fun e ↦ nf (by rw [← hs,e,zero_smul]),hs⟩

theorem equivalent_lines {A B : Projection n 2} {F G : Forms 2}
    (h : TensorEquiv A B) (hw : width B k = 1)
    (hG : G ∈ system A k) (ng : G ≠ 0) (hF : F ∈ system B k) (nf : F ≠ 0) :
    ∃ s a b c d : ℂ, s ≠ 0 ∧ a*d-b*c ≠ 0 ∧
      ∀ x y : ℂ, F (point x y) = s * G (point (a*x+b*y) (c*x+d*y)) := by
  obtain ⟨w,hw'⟩ := covariance h
  have hm : change w G ∈ system B k := by
    rw [← hw' k]
    exact ⟨G,hG,rfl⟩
  obtain ⟨s,hs,e⟩ := generator hw hm (fun e ↦ ng ((change w).map_eq_zero_iff.mp e)) hF nf
  obtain ⟨a,b,c,d,hd,he⟩ := changed_point w
  refine ⟨s,a,b,c,d,hs,hd,fun x y ↦ ?_⟩
  rw [← e,Pi.smul_apply,smul_eq_mul,change_apply,he]

end FiniteHilbert.SymSq.Minors
