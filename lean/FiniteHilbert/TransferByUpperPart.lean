import FiniteHilbert.PartitionTransfer

/-! A cover out of a partition is determined by the larger part size alone. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

theorem Transfer.le_lower (h : Transfer P q p) (k : Transfer P l p) : l ≤ q := by
  by_contra! hlt
  have hg := k.gap
  rcases h.next with he|he
  · omega
  exact he l hlt (by omega) (k.lower.resolve_left (by omega))

theorem Transfer.unique_lower (h : Transfer P q p) (k : Transfer P l p) : q = l :=
  le_antisymm (k.le_lower h) (h.le_lower k)

theorem transfer_gap (hp : p ∈ P.parts) (h : ¬ HasPart P (p-1)) :
    ∃ q, Transfer P q p := by
  let B := (Finset.range p).filter (HasPart P)
  have hb : B.Nonempty := ⟨0,Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (P.parts_pos hp),Or.inl rfl⟩⟩
  let q := B.max' hb
  obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp (B.max'_mem hb)
  have hl : q < p := Finset.mem_range.mp hq
  have hn : q ≠ p-1 := fun e ↦ h (e ▸ hq')
  refine ⟨q,⟨by omega,hp,hq',.inr ?_⟩⟩
  exact fun i hi hj hm ↦ hi.not_ge (Finset.le_max' B i
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,.inr hm⟩))

theorem transfer_part (P : Nat.Partition n) (p : ℕ) :
    (∃ q, Transfer P q p) ↔ p ∈ P.parts ∧
      (¬HasPart P (p-1) ∨ (2 ≤ p ∧ HasPart P (p-2))) := by
  constructor
  · rintro ⟨q,h⟩
    have hg := h.gap
    refine ⟨h.upper,?_⟩
    rcases h.next with he|he
    · exact .inr ⟨by omega,by rw [show p-2 = q by omega]; exact h.lower⟩
    exact .inl fun a ↦ he (p-1) (by omega) (by omega) (a.resolve_left (by omega))
  rintro ⟨hp,h | ⟨hl,hq⟩⟩
  · exact transfer_gap hp h
  exact ⟨p-2,⟨by omega,hp,hq,.inl (by omega)⟩⟩

end FiniteHilbert.Segre.Collision
