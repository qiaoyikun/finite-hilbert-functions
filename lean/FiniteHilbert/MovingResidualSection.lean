import FiniteHilbert.MovingRelationComplement

/-! Extend the values of a section on a basis to polynomially moving linear maps. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}

theorem move_section (h : Compression.Decomposition A L H) (hp : n ≤ 2*p)
    (f : Vec r →ₗ[ℂ] Vec n) (hf : ∀ v, f v ∈ rowPerp (tensor A) p) :
    ∃ g : Law (n+2) → Vec r →ₗ[ℂ] Vec n,
      (∀ v i, PolyOn lawCoordinates (fun z ↦ g z v i)) ∧ g (law A) = f ∧
      ∀ {s} {R : Projection s 2} {Z : Projection n 2},
        Compression.Decomposition Z L R → ∀ v, g (law Z) v ∈ rowPerp (tensor Z) p := by
  obtain ⟨Q,hQ,h0,hq⟩ := move_perp h hp
  let g := fun z ↦ ∑ i : Fin r,
    (LinearMap.proj i : Dual ℂ (Vec r)).smulRight (Q z (f (basisVector i)))
  have he (z) (v : Vec r) : g z v = ∑ i, v i • Q z (f (basisVector i)) := by
    simp only [g,LinearMap.sum_apply,smulRight_apply,proj_apply]
  refine ⟨g,fun v k ↦ ?_,LinearMap.ext fun v ↦ ?_,fun {s R Z} hz v ↦ ?_⟩
  · simp only [he,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact PolyOn.sum (f := fun z i ↦ v i * Q z (f (basisVector i)) k)
      (fun i ↦ (PolyOn.const _ _).mul (hQ _ (LinearMap.proj k)))
  · simp only [he,h0 _ (hf _),← map_smul,← map_sum]
    exact congrArg f (by simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector]
      using (Pi.basisFun ℂ (Fin r)).sum_repr v)
  rw [he]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hq hz _)

end FiniteHilbert.Segre.Kronecker
