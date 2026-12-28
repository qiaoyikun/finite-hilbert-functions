import FiniteHilbert.NineFlags
import FiniteHilbert.NineNormal
import FiniteHilbert.SmallDiagram

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048

theorem check : ∀ i j : Fin 18, (signature i).implies (signature j) →
    j = i ∨ j ∈ Fixed.f9tail.below i := by
  simp only [Flags.implies,signature]
  decide

variable {s : ℕ} (B : FrameAt s)

theorem necessary (i j : Fin 18) (h : Degenerates (table B i) (table B j)) :
    j = i ∨ j ∈ Fixed.f9tail.below i := by
  have h' := necessary_flags B (by omega) (valid_rep _ i) (valid_rep _ j) h
  rw [flags_rep,flags_rep] at h'
  exact check i j h'

theorem orbit_of_flags {i : Fin 18} {D : Data} (hD : Valid D)
    (h : flags (s+3) D = flags (s+3) (rep (s+3) i)) :
    law B D ∈ lawOrbit (table B i) := by
  obtain ⟨j,hj⟩ := cover B _ (mem B hD)
  have h1 := necessary_flags B (by omega) (valid_rep _ j) hD (.of_orbit hj)
  have h2 := necessary_flags B (by omega) hD (valid_rep _ j) (.of_orbit (lawOrbit_symm hj))
  rw [h,flags_rep,flags_rep] at h1 h2
  have he : j = i := Fixed.f9tail.enum.injective (le_antisymm (check i j h2) (check j i h1))
  rwa [← he]

end FiniteHilbert.Nine
