import FiniteHilbert.ConstantPencilRank

/-! Every constant corank one pair consists of a single block. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem discard_zero (F : PairMap U) (H : Projection 0 2) :
    Congruent (orth F (tensor H)) F := by
  refine ⟨LinearEquiv.prodUnique,fun x y ↦ ?_⟩
  rw [orth_apply,show x.2 = 0 from Subsingleton.elim _ _,map_zero,
    LinearMap.zero_apply,add_zero]
  rfl

theorem corank_one_iff :
    ConstantCorank (tensor A) 1 ↔
      ∃ k, n = 2*k+1 ∧ Congruent (tensor A) (block k) := by
  constructor
  · intro hc
    have hs := (singular_iff_nullity (A := A)).mpr fun l hl ↦ by rw [hc l hl]; decide
    obtain ⟨k,r,H,hd,_,hk⟩ := split_singular hs
    have hr : r = 0 := by
      refine all_regular_zero (A := H) fun l hl ↦ ?_
      have he := hc l hl
      rw [split_nullity hk hl] at he
      omega
    subst r
    exact ⟨k,by omega,(split_iff.mp hk).trans (discard_zero _ _)⟩
  rintro ⟨k,_,he⟩ l hl
  exact (he.nullity_eq l).trans (block_nullity k hl)

end FiniteHilbert.Segre.Kronecker
