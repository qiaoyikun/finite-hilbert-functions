import FiniteHilbert.CyclicPairEdges
import FiniteHilbert.SimpleRegularCount

/-! Combine the partition numbers and the dominance edge counts for a simple pencil. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {n : ℕ} {L M N : Blocks ℂ} {x y z : Classes [1,n,2]}
  {a b c t : ℂ} {u : Vec n} {f : ℂ → ℂ}
variable {m : ℕ}
variable {r s : ℕ} {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
variable {rows other : List (Blocks ℂ)}
open Deformation
variable {S T : NonColumn n}
open scoped PartitionOrder

open Four

theorem partEdges_one : partEdges 1 = 0 := by
  haveI : IsEmpty (Edges (Nat.Partition 1)) :=
    ⟨fun e ↦ e.property.ne (Subsingleton.elim _ _)⟩
  simp [partEdges]

theorem first_edges (hn : 3 ≤ n) :
    inside (regularBelow (firstPair hn)) =
      partEdges n - 1 + partEdges (n-1) + partCount (n-1) := by
  have h : 1 ≠ n-1 := by omega
  rw [firstPair,cyclic_edges (r := n-1) _ (by omega) (by omega)]
  simp [pairEdges,pairCount,h,partCount_one,partEdges_one]

theorem singleton_edges {A : Type*} [PartialOrder A] (x : A) : inside {x} = 0 := by
  have he : arrows {x} {x} = ∅ := by
    ext e
    exact iff_of_false (fun h ↦ h.2.2.ne
      ((Set.mem_singleton_iff.mp h.2.1).trans (Set.mem_singleton_iff.mp h.1).symm)) id
  rw [inside,he,Set.ncard_empty]

theorem simple_edges (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    inside (regularBelow x) = partEdges n + partEdges (n-1) + partCount (n-1) := by
  have h := firstPair_lt hn hu hx
  have hh : firstPair hn ∉ SingularPencil.locus n := (pair_rep _ _).regular
  have hd : Disjoint (regularBelow (firstPair hn)) {x} := by
    rw [Set.disjoint_singleton_right]
    exact fun hx' ↦ h.not_ge hx'.1
  rw [simple_below hn hu hx,← Set.union_singleton,layer_count (regular_finite _)
    (Set.finite_singleton _) hd,singleton_edges,Set.ncard_singleton,first_edges]
  · have hp := partEdges_pos (show 2 ≤ n by omega)
    omega
  · rintro y hy _ (rfl : _ = x) hyx
    exact (hyx.le.trans hy.1).not_gt h
  intro y hy
  obtain rfl := Set.mem_singleton_iff.mp hy
  exact ⟨firstPair hn,⟨⟨le_rfl,hh⟩,(simple_cover hn hu hx hh).mpr rfl⟩,
    fun z hz ↦ (simple_cover hn hu hx hz.1.2).mp hz.2⟩

theorem simple_numbers (hn : 3 ≤ n) (hu : Function.Injective u)
    (hx : Represents (singles u) x) :
    (regularBelow x).ncard = partCount n + partCount (n-1) ∧
    inside (regularBelow x) = partEdges n + partEdges (n-1) + partCount (n-1) :=
  ⟨simple_count hn hu hx,simple_edges hn hu hx⟩

end FiniteHilbert.Segre.Collision
