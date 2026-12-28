import FiniteHilbert.ResidualTransfer
import FiniteHilbert.KroneckerIndexSet
import FiniteHilbert.EigenlineReduction
import FiniteHilbert.MultipleRootDirection

/-! Trade an isotropic eigenline in the residual for an increment of one singular index. -/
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
variable {H' : Projection r 2}
variable {P : List ℕ}
open Operator
open scoped Classical
variable {N : Blocks ℂ} {t : ℂ}

theorem raise_index (hy : Presents (P ++ [k]) R y) (hd : s = r+2)
    (h : Regular (tensor R) first) (hr : Records (op h) N) (hc : (rootsOf N).card < s) :
    ∃ x ∈ indexSet n (P ++ [k+1]) r, y < x := by
  obtain ⟨t,v,hv,hi,he⟩ := isotropic_root h hr hc
  obtain ⟨H,b,hh,hb,ht⟩ := eigenline_reduction hd h hv hi he
  have hs : ¬ SingularPencil.Singular H := fun e ↦
    (singular_iff_nullity.mp e first first_ne).ne (nullity_zero.mpr hh).symm
  have hn : n = r + blockSize (P ++ [k+1]) := by
    have hm := hy.size
    simp only [cost_eq,List.length_append,List.sum_append,List.sum_singleton,
      List.length_singleton] at hm ⊢
    omega
  obtain ⟨x,hx⟩ := (presents_iff (n := n) (L := P ++ [k+1]) (H := H)).mpr
    ⟨hn,hs,.inl ⟨k+1,by simp,by omega⟩⟩
  refine ⟨x,⟨H,hx⟩,lt_of_le_of_ne (hx.transfer hy (k := k) ?_ ?_ hb ht) ?_⟩
  · simp [BalancedAt]
  · simp only [List.sum_singleton]; omega
  intro e
  subst x
  have := hy.residual_size hx
  omega

end FiniteHilbert.Segre.Kronecker
