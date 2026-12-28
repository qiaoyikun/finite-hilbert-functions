import FiniteHilbert.OrthogonalNullity

/-! An output relation is exactly a member with full nullity. -/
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

theorem nullity_le (A : Projection n 2) (l : Dual ℂ (Vec 2)) :
    nullity (tensor A) l ≤ n := by
  simpa only [Vec,finrank_pi,Fintype.card_fin] using
    (LinearMap.ker (member (tensor A) l)).finrank_le

theorem nullity_full : nullity (tensor A) l = n ↔ A.dualMap l = 0 := by
  have he : n = finrank ℂ (Vec n) := by simp [Vec]
  constructor
  · intro h
    have hz := ker_eq_top.mp (Submodule.eq_top_of_finrank_eq
      (S := LinearMap.ker (member (tensor A) l)) (h.trans he))
    apply SymSq.hom_ext
    intro x y
    exact (member_zero x).mp (DFunLike.congr_fun hz x) y
  intro h
  have hz : member (tensor A) l = 0 :=
    LinearMap.ext fun x ↦ (member_zero x).mpr fun y ↦
      DFunLike.congr_fun h (SymSq.mul n x y)
  rw [nullity,ker_eq_top.mpr hz,finrank_top,← he]

theorem surjective_iff : Function.Surjective A ↔
    ∀ l : Dual ℂ (Vec 2), l ≠ 0 → nullity (tensor A) l < n := by
  rw [← dualMap_injective_iff,injective_iff_map_eq_zero]
  constructor
  · exact fun h l hl ↦ lt_of_le_of_ne (nullity_le A l) (fun he ↦ hl (h l (nullity_full.mp he)))
  intro h l hl
  exact by_contra fun hn ↦ (h l hn).ne (nullity_full.mpr hl)

end FiniteHilbert.Segre.Kronecker
