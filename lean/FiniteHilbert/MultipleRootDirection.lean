import FiniteHilbert.IsotropicEigenvector
import FiniteHilbert.KroneckerSum

/-! Produce an isotropic direction at a repeated determinant root. -/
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

theorem repeated_weight (hv : valid N) (hc : (rootsOf N).card < size N) :
    ∃ t, 2 ≤ total N t := by
  by_contra! hh
  have hs := (sum_total_iff hv (rootsOf N)).mpr (Finset.Subset.refl _)
  have hb : ∑ t ∈ rootsOf N, total N t ≤ ∑ _t ∈ rootsOf N, 1 :=
    Finset.sum_le_sum fun t _ ↦ Nat.le_of_lt_succ (hh t)
  rw [hs,Finset.sum_const,smul_eq_mul,mul_one] at hb
  exact hc.not_ge hb

theorem isotropic_root (h : Regular (tensor R) first) (hr : Records (op h) N)
    (hc : (rootsOf N).card < s) :
    ∃ (t : ℂ) (v : Vec s), v ≠ 0 ∧ first (tensor R v v) = 0 ∧
      ∀ w, second (tensor R v w) = t * first (tensor R v w) := by
  have hd : size N = s := hr.dim.trans (by simp [Vec])
  obtain ⟨t,ht⟩ := repeated_weight hr.pos (hc.trans_eq hd.symm)
  rw [← profile_total hd.le t,hr.eqn] at ht
  let B := member (tensor R) first
  have ha (x y) : B (shift (op h) t x) y = B x (shift (op h) t y) := by
    change first (tensor R (shift _ _ x) y) = first (tensor R x (shift _ _ y))
    rw [tensor_symm R x]
    simp only [shift_apply,op,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      ratio_spec,tensor_symm R y x]
  obtain ⟨v,hv,he,hi⟩ := ker_to_line B (fun x y ↦ congrArg first (tensor_symm R x y)) ha ht
  refine ⟨t,v,hv,hi,fun w ↦ ?_⟩
  rw [shift_apply,sub_eq_zero] at he
  rw [← ratio_spec h second v w,show ratio h second v = _ from he,map_smul,
    LinearMap.smul_apply,map_smul,smul_eq_mul]

end FiniteHilbert.Segre.Kronecker
