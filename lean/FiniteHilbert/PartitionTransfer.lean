import FiniteHilbert.OneRootArrows

/-! Identify the endpoints of a dominance cover with two part sizes, allowing zero. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

def HasPart (P : Nat.Partition n) (q : ℕ) := q = 0 ∨ q ∈ P.parts

structure Transfer (P : Nat.Partition n) (q p : ℕ) : Prop where
  gap : q+2 ≤ p
  upper : p ∈ P.parts
  lower : HasPart P q
  next : p = q+2 ∨ ∀ i, q < i → i < p → i ∉ P.parts

def MovesTo (P Q : Nat.Partition n) (q p : ℕ) :=
  Move (atLabel 0 P) (atLabel 0 Q) 0 q p

theorem block_at (P : Nat.Partition n) (a : ℂ) (p : ℕ) :
    (a,p) ∈ atLabel 0 P ↔ a = 0 ∧ p ∈ P.parts := by
  simp [atLabel,eq_comm,and_comm]

theorem Transfer.adjacent (h : Transfer P q p) : Adjacent (atLabel 0 P) 0 q p := by
  simpa [Adjacent,block_at] using h.next

theorem transfer_iff (P Q : Nat.Partition n) :
    partitionEdge P Q ↔ ∃ q p, Transfer P q p ∧ MovesTo P Q q p := by
  rw [partitionEdge,← (single_fixed n).profile_cover,
    profile_cover_iff (label_valid _ _) (label_valid _ _) (by rw [label_size,label_size])]
  constructor
  · rintro ⟨a,q,p,hm,ha⟩
    obtain ⟨hp,hq⟩ := hm.interval.blocks hm.mono
    obtain ⟨rfl,hp'⟩ := (block_at ..).mp hp
    refine ⟨q,p,⟨hm.gap,hp',?_,?_⟩,hm⟩
    · rcases Nat.eq_zero_or_pos q with e|e
      · exact .inl e
      exact .inr ((block_at ..).mp (hq e)).2
    simpa [Adjacent,block_at] using ha
  rintro ⟨q,p,h,hm⟩
  exact ⟨0,q,p,hm,h.adjacent⟩

end FiniteHilbert.Segre.Collision
