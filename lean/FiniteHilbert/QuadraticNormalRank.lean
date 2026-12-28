import FiniteHilbert.BoundedMemberRanks
import FiniteHilbert.AdjoinGenerators

/-! Define the normal rank of any quadratic system on algebra classes. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

theorem rankAtMost.active (ha : law A ∈ orbit x) : rankAtMost A (activeDim x) := by
  rw [active_rank ha]
  intro l
  let f : (Vec n →ₗ[ℂ] Vec q) →ₗ[ℂ] Dual ℂ (Vec n) := l.compRight
  have he : member (tensor A) l = f.comp (tensor A) := rfl
  rw [he,LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

theorem bound_exists (x : Classes [1,n,q]) :
    ∃ b : ℕ, ∀ A : Projection n q, law A ∈ orbit x → rankAtMost A b :=
  ⟨activeDim x,fun _ h ↦ rankAtMost.active h⟩

def normalRank (x : Classes [1,n,q]) := Nat.find (bound_exists x)

theorem normal_spec (ha : law A ∈ orbit x) : rankAtMost A (normalRank x) :=
  Nat.find_spec (bound_exists x) A ha

theorem normal_le (ha : law A ∈ orbit x) : normalRank x ≤ b ↔ rankAtMost A b := by
  refine ⟨fun h l ↦ (normal_spec ha l).trans h,fun h ↦ ?_⟩
  exact Nat.find_min' (bound_exists x) fun _ hg ↦ h.restricts ((le_restricts ha hg).mp le_rfl)

theorem normal_active (x : Classes [1,n,q]) : normalRank x ≤ activeDim x := by
  obtain ⟨A,ha⟩ := projection_in_orbit x
  exact (normal_le ha).mpr (rankAtMost.active ha)

theorem normal_restricts (ha : law A ∈ orbit x) (hb : law B ∈ orbit z)
    (h : Restricts A B) : normalRank z ≤ normalRank x :=
  (normal_le hb).mpr ((normal_spec ha).restricts h)

theorem normal_mono (h : y ≤ x) : normalRank y ≤ normalRank x := by
  obtain ⟨A,ha⟩ := projection_in_orbit x
  obtain ⟨B,hb⟩ := projection_in_orbit y
  exact normal_restricts ha hb ((le_restricts ha hb).mp h)

theorem normal_adjoin (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) (x : Classes [1,n,q]) :
    normalRank (adjoin hn hq hm x) = normalRank x := by
  obtain ⟨A,B,ha,hb,h⟩ := (adjoin_spec hn hq hm x).1
  exact le_antisymm (normal_restricts ha hb h.forward) (normal_restricts hb ha h.backward)

end FiniteHilbert.Segre.Kronecker
