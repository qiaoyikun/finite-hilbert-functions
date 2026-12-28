import FiniteHilbert.DropProfile

/-! Distribution of the codimensions of covers in a fixed Hilbert function. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert
open Drops

variable {H : HF}

def Drops.ofSize (H : HF) (k : ℕ) : Set (Classes H × Classes H) :=
  {p | Arrow p.1 p.2 ∧ value p = k}

theorem Drops.positive {p : Classes H × Classes H} (h : Arrow p.1 p.2) :
    0 < value p := Nat.sub_pos_of_lt (dimension_strictMono H h.lt)

namespace Row
variable (r : Row H)

theorem large_bij : Set.BijOn value (large H) (Set.Icc 2 (r.largeCount+1)) := r.drop_profile

theorem large_count : Nat.card (large H) = r.largeCount := by
  rw [Nat.card_congr (r.large_bij.equiv value),Nat.card_eq_fintype_card,Fintype.card_Icc,Nat.card_Icc]
  omega

theorem unit_count : Nat.card (ofSize H 1) + r.largeCount = r.numbers.2 := by
  classical
  haveI := r.finite
  have hs : Disjoint (ofSize H 1) (large H) := by
    apply Set.disjoint_left.mpr
    rintro p ⟨_,he⟩ ⟨_,hl⟩
    omega
  have he : ofSize H 1 ∪ large H =
      {p : Classes H × Classes H | Arrow p.1 p.2} := by
    ext p
    change (Arrow p.1 p.2 ∧ value p = 1 ∨ Arrow p.1 p.2 ∧ 1 < value p) ↔ Arrow p.1 p.2
    refine ⟨fun h ↦ h.elim And.left And.left,fun h ↦ ?_⟩
    have := Drops.positive h
    rcases (by omega : value p = 1 ∨ 1 < value p) with h'|h'
    · exact .inl ⟨h,h'⟩
    exact .inr ⟨h,h'⟩
  rw [← r.large_count,← Nat.card_sum,← Nat.card_congr (Equiv.Set.union hs),he]
  exact r.counts.covers

theorem large_unique {k : ℕ} (hk : 2 ≤ k) :
    (∃! p : Classes H × Classes H, Arrow p.1 p.2 ∧ value p = k) ↔ k ≤ r.largeCount+1 := by
  constructor
  · rintro ⟨p,⟨ha,rfl⟩,_⟩
    exact (r.large_bij.mapsTo (show p ∈ large H from ⟨ha,hk⟩)).2
  intro hu
  obtain ⟨p,hp,hv⟩ := r.large_bij.surjOn (show k ∈ Set.Icc 2 (r.largeCount+1) from ⟨hk,hu⟩)
  refine ⟨p,⟨hp.1,hv⟩,?_⟩
  rintro q ⟨ha,he⟩
  exact r.large_bij.injOn ⟨ha,by omega⟩ hp (he.trans hv.symm)

theorem drop_count (k : ℕ) :
    Nat.card (ofSize H k) = if k = 1 then r.numbers.2-r.largeCount
      else if 2 ≤ k ∧ k ≤ r.largeCount+1 then 1 else 0 := by
  by_cases hk : k = 1
  · rw [if_pos hk,hk]
    exact Nat.eq_sub_of_add_eq r.unit_count
  rw [if_neg hk]
  split
  · rename_i h
    obtain ⟨p,hp,he⟩ := (r.large_unique h.1).mpr h.2
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b ↦ Subtype.ext ((he _ a.property).trans (he _ b.property).symm)⟩,⟨p,hp⟩⟩
  rename_i h
  apply Nat.card_eq_zero.mpr
  left
  refine ⟨?_⟩
  rintro ⟨p,ha,hv⟩
  have := Drops.positive ha
  have hl : p ∈ large H := ⟨ha,by omega⟩
  have := (r.large_bij.mapsTo hl).2
  omega

theorem unit_iff : UnitSteps (orbitDimension (H := H)) ↔ r.largeCount = 0 := by
  constructor
  · intro hu
    by_contra hn
    obtain ⟨⟨a,b⟩,⟨hab,hd⟩,_⟩ := (r.large_unique (k := 2) le_rfl).mpr (by omega)
    have := hu (show b ⋖ a from hab)
    change orbitDimension a - orbitDimension b = 2 at hd
    omega
  intro h a b hab
  have hh := dimension_strictMono H hab.lt
  by_contra hn
  have hl : (b,a) ∈ large H := ⟨hab,by change 1 < orbitDimension b - orbitDimension a; omega⟩
  have ht := r.large_bij.mapsTo hl
  have := ht.1
  have := ht.2
  omega

end Row
end FiniteHilbert
