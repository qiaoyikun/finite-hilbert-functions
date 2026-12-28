import FiniteHilbert.QuadraticNormalRank
import FiniteHilbert.KroneckerClassCriterion

/-! Read normal rank from the length of the singular list. -/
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

theorem member_size (A : Projection n 2) (l : Dual ℂ (Vec 2)) :
    finrank ℂ (LinearMap.range (member (tensor A) l)) + nullity (tensor A) l = n := by
  rw [nullity,LinearMap.finrank_range_add_finrank_ker]
  simp [Vec]

theorem normal_size (ha : law A ∈ orbit x) (h : Compression.Decomposition A L H) :
    normalRank x + L.length = n := by
  obtain ⟨l,hl,he⟩ := (least_nullity h).1
  have he' := member_size A l
  have hb := normal_spec ha l
  have hu : normalRank x ≤ n - L.length := by
    refine (normal_le ha).mpr fun v ↦ ?_
    by_cases hv : v = 0
    · have hz : member (tensor A) v = 0 := by
        subst v
        exact LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
      rw [hz,LinearMap.range_zero,finrank_bot]
      exact Nat.zero_le _
    have := (least_nullity h).2 ⟨v,hv,rfl⟩
    have := member_size A v
    omega
  omega

theorem Presents.normal (h : Presents L H x) : normalRank x + L.length = n := by
  obtain ⟨_,ha,h⟩ := h
  exact normal_size ha h

theorem normal_attained (ha : law A ∈ orbit x) :
    ∃ l : Dual ℂ (Vec 2), l ≠ 0 ∧
      finrank ℂ (LinearMap.range (member (tensor A) l)) = normalRank x := by
  obtain ⟨L,r,H,h⟩ := decomposition A
  obtain ⟨l,hl,he⟩ := (least_nullity h).1
  have := member_size A l
  have := normal_size ha h
  exact ⟨l,hl,by omega⟩

theorem singular_iff_rank :
    x ∈ SingularPencil.locus n ↔ normalRank x < n := by
  obtain ⟨L,r,H,h⟩ := presentation x
  rw [h.singular,← List.length_pos_iff]
  have := h.normal
  omega

end FiniteHilbert.Segre.Kronecker
