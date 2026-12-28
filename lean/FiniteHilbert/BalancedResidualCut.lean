import FiniteHilbert.BalancedRestrictionLimit
import FiniteHilbert.LimitOfCompletions

/-! Reduce degeneration from a balanced source to an ordered restriction of its residual. -/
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
variable {T E : Submodule ℂ (Vec n)}

theorem recovered_cut (h : Compression.Decomposition A L H)
    (e : Vec m ≃ₗ[ℂ] recoveredSpace A) :
    Cut (pull A ((recoveredSpace A).subtype.comp e.toLinearMap) LinearMap.id) H := by
  obtain ⟨q,s,hs,hq,he⟩ := recover_half h
  let b := (recoveredSpace A).subtype.comp e.toLinearMap
  let g := e.symm.toLinearMap.comp (s.codRestrict (recoveredSpace A) hs)
  have hg (x) : b (g x) = s x := by
    simp only [b,g,LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
    rfl
  have ht : pull (pull A b LinearMap.id) g LinearMap.id = H := by
    apply SymSq.hom_ext
    intro x y
    rw [← tensor_apply,← tensor_apply,tensor_pull,tensor_pull,LinearMap.id_apply,
      LinearMap.id_apply,hg,hg,he _ (hs _) _ (hs _),hq,hq]
  exact ht ▸ Cut.of_pull (pull A b LinearMap.id) g

theorem balanced_cut (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    (hm : m + L.sum = n) {b : Vec m →ₗ[ℂ] Vec n} (hb : Function.Injective b)
    (hc : Cut H (pull Z b LinearMap.id)) : SymSq.Fixed.Limit A Z := by
  have hd : finrank ℂ (Vec m) = finrank ℂ (recoveredSpace A) := by
    have hi : finrank ℂ (recoveredSpace A) + L.sum = n := perp_dimension h (by omega)
    rw [← Nat.add_right_cancel (hm.trans hi.symm)]
    simp [Vec]
  let e := LinearEquiv.ofFinrankEq _ _ hd
  refine lift_completion hb ?_ (cut_iff.mp ((recovered_cut h e).trans hc))
  intro Y g he
  let f := e.symm.trans g.symm
  refine balanced_embedding h hl (a := b.comp f.toLinearMap) (hb.comp f.injective) ?_
  intro x y
  simp only [f,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
    he,tensor_pull,LinearMap.id_apply,g.apply_symm_apply,e.apply_symm_apply]
  rfl

end FiniteHilbert.Segre.Kronecker
