import FiniteHilbert.FactoredRestrictionRank

/-! A regular compression of maximal size retains the entire residual. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}

set_option maxHeartbeats 500000 in
theorem FactorsOn.full {l : Dual ℂ (Vec 2)} (he : FactorsOn B H q) (hb : Regular (tensor B) l)
    (hm : m = r+2*d) (hi : m ≤ finrank ℂ I + d) :
    Regular (tensor H) l ∧ Function.Surjective q ∧
      finrank ℂ (ker q) = d ∧ finrank ℂ I + d = m := by
  let D := member (tensor H) l
  let g := D.comp q
  have hk : finrank ℂ (ker g) + finrank ℂ I ≤ m := he.kernel hb
  have hd : finrank ℂ (Dual ℂ (Vec r)) = r := Subspace.dual_finrank_eq.trans (by simp [Vec])
  have hf := g.finrank_range_add_finrank_ker
  have hr := (LinearMap.range g).finrank_le
  have heq : finrank ℂ (LinearMap.range g) = finrank ℂ (Dual ℂ (Vec r)) := by omega
  have hg : Function.Surjective g := range_eq_top.mp (Submodule.eq_top_of_finrank_eq heq)
  have hs : Function.Surjective D := by
    intro y
    obtain ⟨x,hx⟩ := hg y
    exact ⟨q x,hx⟩
  have hh : Function.Injective D := (injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mpr hs
  have hz : ker q = ker g := by
    apply Submodule.ext
    intro x
    change q x = 0 ↔ D (q x) = 0
    rw [LinearMap.map_eq_zero_iff D hh]
  refine ⟨⟨hh,hs⟩,?_,by rw [hz]; omega,by omega⟩
  intro y
  obtain ⟨x,hx⟩ := hg (D y)
  exact ⟨x,hh hx⟩

end FiniteHilbert.Segre.Kronecker
