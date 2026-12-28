import FiniteHilbert.LaurentRestriction
import FiniteHilbert.CrossVectors
import FiniteHilbert.CrossCombinations

/-! Keep the residual pair and the constant cross products of a Laurent family. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}
variable {t : Vec k} {d : ℂ}
variable {α β : Vec m →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec m)} {w : Vec m →ₗ[ℂ] Vec r}

def CrossBlock (B : Projection m 2) (t : Vec k) (d : ℂ)
    (α β : Vec m →ₗ[ℂ] Vec k) (γ : Dual ℂ (Vec m)) :=
  ∀ x y, tensor B x y =
    cross t d (β x) (α y) (γ y) + cross t d (β y) (α x) (γ x)

theorem cross_model (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (hn : p.natDegree = q.natDegree + 2*k + 1) (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (hb : CrossBlock B t d α β γ) (e : Vec n ≃ₗ[ℂ] AdjoinRoot p)
    (g : Vec r ≃ₗ[ℂ] AdjoinRoot q) (w : Vec m →ₗ[ℂ] Vec r) :
    Cut (display hp q e) (B + pull (display hq (-v) g) w LinearMap.id) := by
  obtain ⟨U,V,Z,hu,hw,hv,hz⟩ := cross_vectors hp hq h hn ht hd
  let F := e.symm.toLinearMap
  let P := F.comp ((combine U).comp β)
  let W := F.comp ((embedShort p u hq).comp (g.toLinearMap.comp w))
  let Q := F.comp ((combine V).comp α - γ.smulRight Z)
  apply cut_laurent P W Q
  · intro x y
    simp only [display_eq,P,F,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,combine_zero hu]
  · intro x y
    simp only [display_eq,P,F,W,LinearMap.comp_apply,LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply,combine_left,hw,smul_zero,Finset.sum_const_zero]
  intro x y
  change tensor B x y + tensor (pull (display hq (-v) g) w LinearMap.id) x y = _
  simp only [hb x y,tensor_pull,LinearMap.id_apply,display_eq,P,F,W,Q,LinearMap.comp_apply,
    LinearMap.sub_apply,LinearMap.smulRight_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,
    combine_cross hv hz,compress_tensor hp hq h (show q.natDegree < p.natDegree by omega)]

end FiniteHilbert.Segre.Compression
