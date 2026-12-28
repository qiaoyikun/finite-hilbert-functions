import FiniteHilbert.RegularHyperplaneSlice
import FiniteHilbert.RadicalFactor
import FiniteHilbert.PencilOperator

/-! Reduce a regular pair along an isotropic eigenline, preserving its first regular member. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {m r s : ℕ} {R : Projection s 2}
variable {Y : Submodule ℂ (Vec s)} {w : Y} {g : Dual ℂ Y}
variable {t : ℂ}

set_option maxHeartbeats 500000 in
theorem regular_on_slice
    (hs : ∀ x : Y, g x = 0 → (∀ y : Y, g y = 0 → first (tensor R x.val y.val) = 0) → x = 0)
    (d : Vec r ≃ₗ[ℂ] ker g) :
    Regular (tensor (pull R (Y.subtype.comp ((ker g).subtype.comp d.toLinearMap))
      LinearMap.id)) first := by
  let a := Y.subtype.comp ((ker g).subtype.comp d.toLinearMap)
  have hi : Function.Injective (member (tensor (pull R a LinearMap.id)) first) := by
    rw [← ker_eq_bot,ker_eq_bot']
    intro x hx
    apply d.injective
    rw [d.map_zero]
    apply Subtype.ext
    refine hs (d x).val (d x).property ?_
    intro y hy
    obtain ⟨z,hz⟩ := d.surjective ⟨y,hy⟩
    have he := LinearMap.congr_fun hx z
    rw [member_apply,tensor_pull,LinearMap.id_apply,LinearMap.zero_apply] at he
    change first (tensor R (d x).val.val (d z).val.val) = 0 at he
    rw [hz] at he
    exact he
  exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp hi⟩

set_option maxHeartbeats 800000 in
theorem eigenline_reduction (hd : s = r+2) (h : Regular (tensor R) first)
    {v : Vec s} (hv : v ≠ 0) (hi : first (tensor R v v) = 0)
    (he : ∀ z, second (tensor R v z) = t * first (tensor R v z)) :
    ∃ (H : Projection r 2) (b : Vec (r+1) →ₗ[ℂ] Vec s),
      Regular (tensor H) first ∧ Function.Injective b ∧ Cut H (pull R b LinearMap.id) := by
  let B := member (tensor R) first
  let Y := ker (B v)
  have hn : B v ≠ 0 := fun e ↦ hv (h.1 (e.trans (map_zero B).symm))
  have hd' : finrank ℂ Y = r+1 := by
    have hm : finrank ℂ Y + 1 = s :=
      (Dual.finrank_ker_add_one_of_ne_zero hn).trans (by simp [Vec])
    omega
  let e := LinearEquiv.ofFinrankEq (Vec (r+1)) Y (R := ℂ) (by rw [hd']; simp [Vec])
  let w : Y := ⟨v,hi⟩
  have hw (y : Y) : tensor R w.val y.val = 0 := by
    have hy : first (tensor R v y.val) = 0 := y.property
    change tensor R v y.val = 0
    apply split_rows
    · rw [hy,map_zero]
    rw [he,hy,mul_zero,map_zero]
  obtain ⟨g,hg,hs⟩ := regular_slice (B := B) (fun x y ↦ congrArg first (tensor_symm R x y))
    h.1 hv hi
  have hgn : g ≠ 0 := fun hz ↦ one_ne_zero (hg.symm.trans (LinearMap.congr_fun hz w))
  have hdim : finrank ℂ (ker g) = r := Nat.add_right_cancel
    ((Dual.finrank_ker_add_one_of_ne_zero hgn).trans hd')
  letI := Module.Free.of_divisionRing ℂ ↥(ker g)
  let d := LinearEquiv.ofFinrankEq (Vec r) (ker g) (R := ℂ) (by rw [hdim]; simp [Vec])
  refine ⟨pull R (Y.subtype.comp ((ker g).subtype.comp d.toLinearMap)) LinearMap.id,
    Y.subtype.comp e.toLinearMap,?_,Y.subtype_injective.comp e.injective,?_⟩
  · exact regular_on_slice (Y := Y) (g := g) (R := R) hs d
  exact radical_factor (w := w) (g := g) hw hg e d

end FiniteHilbert.Segre.Kronecker
