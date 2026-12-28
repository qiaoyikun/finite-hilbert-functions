import FiniteHilbert.QuadraticPerturbation
import FiniteHilbert.SelectGenerators

/-! Choose minimal generators among the vectors of a radical basis. -/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.SymSq

variable {n q : ℕ} {a : Classes [1,n,q]}

theorem select_inputs (f : Vec (n+q) →ₗ[ℂ] Vec n) (hf : Function.Surjective f) :
    ∃ (j : Fin n → Fin (n+q)) (g : Vec n ≃ₗ[ℂ] Vec n),
      ∀ i, g (basisVector i) = f (basisVector (j i)) := by
  have hv : Submodule.span ℂ (Set.range (f ∘ Pi.basisFun ℂ (Fin (n+q)))) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,Basis.span_eq,Submodule.map_top,
      LinearMap.range_eq_top.mpr hf]
  obtain ⟨j,b,hb⟩ := Presentation.select_basis _ hv (by simp [Vec] : finrank ℂ (Vec n) = n)
  refine ⟨j,b.equivFun.symm,fun i ↦ ?_⟩
  simp only [Function.comp_apply] at hb
  rw [bv (j i),← hb]
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext l
  simp [basisVector,Pi.single_apply,Finsupp.single_apply,eq_comm]

theorem products_from_table {β : Law (n+q)} (hβ : β ∈ orbit a) :
    ∃ (B : Projection n q) (j : Fin n → Fin (n+q)) (e : Vec q →ₗ[ℂ] Vec (n+q)),
      law B ∈ orbit a ∧ Function.Injective e ∧
        ∀ i l, e (B (basis n s(i,l))) = β (basisVector (j i)) (basisVector (j l)) := by
  obtain ⟨A,ha⟩ := projection_in_orbit a
  obtain ⟨u,hu⟩ := (show law A ∈ lawOrbit β from lawOrbit_trans (lawOrbit_symm hβ) ha)
  let f : Vec (n+q) →ₗ[ℂ] Vec n := (Quad.front n q).comp u.toLinearMap
  have hf : Function.Surjective f := by
    intro x
    refine ⟨u.symm (Quad.left n q x),?_⟩
    simp [f]
  obtain ⟨j,g,hg⟩ := select_inputs f hf
  let B := pull A g.toLinearMap LinearMap.id
  let e : Vec q →ₗ[ℂ] Vec (n+q) := u.symm.toLinearMap.comp (Quad.right n q)
  have hb : law B ∈ orbit a := lawOrbit_trans ha
    (pull_invertible A (f := g.toLinearMap) (g := LinearMap.id) g.bijective Function.bijective_id)
  refine ⟨B,j,e,hb,u.symm.injective.comp (Quad.right_injective n q),fun i l ↦ ?_⟩
  apply u.injective
  rw [hu,law_apply,← mul_basis]
  change u (u.symm (Quad.right n q (tensor B _ _))) = _
  rw [LinearEquiv.apply_symm_apply,tensor_pull]
  simp only [LinearMap.id_apply,LinearEquiv.coe_coe,hg]
  rfl

end FiniteHilbert.SymSq
