import FiniteHilbert.QuadraticRestriction
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring

/-! Linear changes of either factor may be singular in a specialization test. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}

open Filter

def perturb (f : End ℂ (Vec n)) (t : ℂ) := f - t • (1 : End ℂ (Vec n))

theorem perturb_good (f : End ℂ (Vec n)) :
    ∀ᶠ t in cofinite, Function.Bijective (perturb f t) := by
  rw [eventually_cofinite]
  apply f.finite_hasEigenvalue.subset
  intro t ht
  change ¬Function.Bijective (perturb f t) at ht
  by_contra hn
  have he : f.eigenspace t = ⊥ := not_not.mp
    (fun hh ↦ hn (End.hasEigenvalue_iff.mpr hh))
  have hi : Function.Injective (perturb f t) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    change f x - t • x = 0 at hx
    exact (show x ∈ (⊥ : Submodule ℂ (Vec n)) from
      he ▸ (End.mem_eigenspace_iff.mpr (sub_eq_zero.mp hx)))
  exact ht ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

theorem pull_invertible (A : Projection n q) {f : End ℂ (Vec n)} {g : End ℂ (Vec q)}
    (hf : Function.Bijective f) (hg : Function.Bijective g) :
    law (pull A f g) ∈ lawOrbit (law A) := by
  let u := LinearEquiv.ofBijective f hf
  let v := LinearEquiv.ofBijective g hg
  let e := ((Quad.split n q).trans (u.symm.prodCongr v)).trans (Quad.split n q).symm
  have hr (x) : e (right n q x) = right n q (g x) := by
    change (Quad.split n q).symm ((u.symm.prodCongr v)
      (Quad.split n q ((Quad.split n q).symm (0,x)))) = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply,map_zero]
    rfl
  have hl (x) : f (front n q (e x)) = front n q x := by
    change u (Quad.split n q ((Quad.split n q).symm
      ((u.symm.prodCongr v) (Quad.split n q x)))).1 = _
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.prodCongr_apply]
    exact u.apply_symm_apply _
  refine ⟨e,fun x y ↦ ?_⟩
  rw [law_tensor,hr,law_tensor,tensor_pull,hl,hl]

theorem pull_curve (A : Projection n q) (f : End ℂ (Vec n)) (g : End ℂ (Vec q)) :
    PolynomialCurve (fun t ↦ law (pull A (perturb f t) (perturb g t))) := by
  rintro ⟨i,j,k⟩
  let x := front n q (basisVector i)
  let y := front n q (basisVector j)
  let P (u v : Vec n) :=
    Polynomial.C (right n q (g (tensor A u v)) k) -
    Polynomial.X * Polynomial.C (right n q (tensor A u v) k)
  refine ⟨P (f x) (f y) - Polynomial.X * P (f x) y -
    Polynomial.X * (P x (f y) - Polynomial.X * P x y),fun t ↦ ?_⟩
  simp only [lawCoordinates,law_tensor,tensor_pull,perturb,LinearMap.sub_apply,
    LinearMap.smul_apply,End.one_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,P,x,y,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X]
  ring

end FiniteHilbert.SymSq
