import FiniteHilbert.PartitionTransfer

/-! The moving interval and the changed partition determine one another at fixed source. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

theorem Transfer.realize (h : Transfer P q p) : ∃ Q, MovesTo P Q q p := by
  have hg : q < p := by have := h.gap; omega
  have hp : ((0:ℂ),p) ∈ atLabel 0 P := (block_at ..).mpr ⟨rfl,h.upper⟩
  have hq : 0 < q → ((0:ℂ),q) ∈ atLabel 0 P :=
    fun hq ↦ (block_at ..).mpr ⟨rfl,h.lower.resolve_left hq.ne'⟩
  obtain ⟨L,he⟩ := pair_of_blocks hg hp hq
  have hm := move_of_pair h.gap he
  have v : valid (withPair 0 p q L) :=
    fun z hz ↦ label_valid 0 P z (he.mem_iff.mpr hz)
  have v' := (pair_valid 0 (p-1) (q+1) L).mpr ((pair_valid ..).mp v)
  have hs : size (atLabel 0 P) = size (withPair 0 (p-1) (q+1) L) :=
    (show size (atLabel 0 P) = size (withPair 0 p q L) from (he.map _).sum_eq).trans
      (pair_fixed_size hg _ _).symm
  obtain ⟨Q,hQ⟩ := (single_fixed n).full P _ v'
    (funext fun t ↦ (hm.mono.totals (label_valid _ _) hs t).symm)
  refine ⟨Q,h.gap,fun t j ↦ ?_⟩
  exact (congrFun (perm_profile hQ t) j).symm.trans (hm.formula t j)

theorem MovesTo.unique (h : MovesTo P Q q p) (k : MovesTo P R q p) : Q = R := by
  have he : (atLabel 0 Q).Perm (atLabel 0 R) := by
    rw [profile_iff (label_valid _ _) (label_valid _ _)]
    intro t j
    exact (h.formula t j).trans (k.formula t j).symm
  apply Nat.Partition.ext
  simpa [label_parts] using parts_iff.mp he 0

theorem MovesTo.endpoints (h : MovesTo P Q q p) (ha : Transfer P q p)
    (k : MovesTo P Q l r) : q = l ∧ p = r :=
  (Move.endpoints h ha.adjacent h.mono (fun _ _ ↦ le_rfl) k.interval).2

end FiniteHilbert.Segre.Collision
