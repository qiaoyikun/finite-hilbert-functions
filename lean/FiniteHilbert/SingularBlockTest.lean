import FiniteHilbert.OrthogonalNullity

/-! Read the singular locus directly from the list of block indices. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

theorem first_ne : (first : Dual ℂ (Vec 2)) ≠ 0 := by
  intro h
  exact one_ne_zero ((ray_first 0).symm.trans (DFunLike.congr_fun h _))

theorem slope_ne (s : ℂ) : atSlope s ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (ray (s+1))
  rw [atSlope_ray,add_sub_cancel_left,LinearMap.zero_apply] at he
  exact one_ne_zero he

theorem nullity_zero [FiniteDimensional ℂ U] :
    nullity F l = 0 ↔ Regular F l := by
  rw [nullity,Submodule.finrank_eq_zero,ker_eq_bot]
  exact ⟨fun h ↦ ⟨h,(injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp h⟩,fun h ↦ h.1⟩

theorem singular_iff_nullity :
    SingularPencil.Singular A ↔ ∀ l : Dual ℂ (Vec 2), l ≠ 0 → 0 < nullity (tensor A) l := by
  rw [SingularPencil.singular_iff]
  have he (l : Dual ℂ (Vec 2)) : 0 < nullity (tensor A) l ↔
      ∃ x, x ≠ 0 ∧ ∀ y, l (tensor A x y) = 0 := by
    rw [Nat.pos_iff_ne_zero,nullity,Ne,Submodule.finrank_eq_zero,← Ne,
      Submodule.ne_bot_iff]
    simp only [mem_ker,member_zero,and_comm]
  constructor
  · exact fun h l _ ↦ (he l).mpr (h l)
  intro h l
  by_cases hl : l = 0
  · obtain ⟨x,hx,_⟩ := (he first).mp (h first first_ne)
    exact ⟨x,hx,fun _ ↦ by rw [hl,LinearMap.zero_apply]⟩
  exact (he l).mp (h l hl)

theorem split_singular_of (h : SplitBlock A k H) : SingularPencil.Singular A := by
  refine singular_iff_nullity.mpr fun l hl ↦ ?_
  rw [split_nullity h hl]
  omega

theorem list_nonempty_iff {L : List ℕ} (h : Compression.Decomposition A L H) :
    L ≠ [] ↔ SingularPencil.Singular A := by
  cases h with
  | done hr => simp [hr]
  | step hk _ => simp [split_singular_of hk]

end FiniteHilbert.Segre.Kronecker
