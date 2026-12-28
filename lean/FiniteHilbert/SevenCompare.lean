import FiniteHilbert.SevenTests
import FiniteHilbert.SevenNormal
import FiniteHilbert.SmallDiagram

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

/- The last condition only separates two rows over D when the tail is long. -/
def signature (long : Prop) (i : Fin 14) : Flags :=
  ⟨i ∈ [1,4,7,8,10,11,12,13],
    i ∈ [2,5,7,9,10,11,12,13],
    i ∈ [3,4,5,6,8,9,10,12,13],
    i ∈ [6,8,9,10,12,13],
    i ∈ [9,12,13],
    i ∈ [8,12,13],
    i = 13,
    long ∧ i ∈ [11,12,13]⟩

set_option maxHeartbeats 1200000 in
theorem flags_rep (e : ℕ) (i : Fin 14) : flags e (rep i) = signature (7 ≤ e) i := by
  fin_cases i <;> simp +decide [flags,rep,rowR,rowD,rowO,signature]

def short : Fin 13 → Fin 14 := ![0,1,2,3,4,5,6,7,8,9,10,12,13]

theorem short_range : ∀ i : Fin 14, i ≠ 11 → ∃ j, short j = i := by decide

set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

private theorem long_check : ∀ i j : Fin 14,
    (signature True i).implies (signature True j) → j = i ∨ j ∈ Fixed.f7long.below i := by
  simp only [Flags.implies,signature]
  decide

private theorem short_check : ∀ i j : Fin 13,
    (signature False (short i)).implies (signature False (short j)) →
      j = i ∨ j ∈ Fixed.f7short.below i := by
  simp only [Flags.implies,signature]
  decide

variable {s : ℕ} (B : FrameAt s)

theorem necessary_long (he : 7 ≤ s+5) (i j : Fin 14) (h : Degenerates (table B i) (table B j)) :
    j = i ∨ j ∈ Fixed.f7long.below i := by
  have h' := necessary_flags B (by omega) (valid_rep i) (valid_rep j) h
  rw [flags_rep,flags_rep,eq_true he] at h'
  exact long_check i j h'

theorem necessary_short (he : s+5 = 5) (i j : Fin 13)
    (h : Degenerates (table B (short i)) (table B (short j))) :
    j = i ∨ j ∈ Fixed.f7short.below i := by
  have h' := necessary_flags B (by omega) (valid_rep (short i)) (valid_rep (short j)) h
  rw [flags_rep,flags_rep,eq_false (by omega : ¬7 ≤ s+5)] at h'
  exact short_check i j h'

theorem orbit_of_flags (hs : s+5 ≠ 6) {i : Fin 14} (hi : s+5 = 5 → i ≠ 11)
    {D : Data} (hD : Valid D) (h : flags (s+5) D = flags (s+5) (rep i)) :
    law B D ∈ lawOrbit (table B i) := by
  obtain ⟨j,hj,hj'⟩ := cover B hs _ (mem B hs hD)
  have h1 := necessary_flags B (by omega) (valid_rep j) hD (.of_orbit hj')
  have h2 := necessary_flags B (by omega) hD (valid_rep j) (.of_orbit (lawOrbit_symm hj'))
  rw [h,flags_rep,flags_rep] at h1 h2
  suffices j = i by rwa [← this]
  by_cases h5 : s+5 = 5
  · obtain ⟨a,rfl⟩ := short_range i (hi h5)
    obtain ⟨b,rfl⟩ := short_range j (hj h5)
    rw [eq_false (by omega : ¬7 ≤ s+5)] at h1 h2
    apply congrArg short
    apply Fixed.f7short.enum.injective
    exact le_antisymm (short_check a b h2) (short_check b a h1)
  rw [eq_true (by omega : 7 ≤ s+5)] at h1 h2
  apply Fixed.f7long.enum.injective
  exact le_antisymm (long_check i j h2) (long_check j i h1)

end FiniteHilbert.Seven
