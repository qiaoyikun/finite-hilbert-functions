import FiniteHilbert.CompressionObstruction
import FiniteHilbert.UniversalCompression
import FiniteHilbert.ThinProfile

/-! One regular hyperplane restriction away from the spectrum detects cyclicity. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem witness_iff (ha : SymSq.Fixed.Has A L) {D : Projection m 2} (hm : n = m+1)
    (hd : RegularAway (rootsOf L) D) : Cut A D ↔ Thin L := by
  refine ⟨fun h ↦ (thin_iff ha.valid).mpr fun t ↦ ?_,fun ht ↦ every_cut ha ht (by omega) D⟩
  have hu := cut_bound ha (by omega) hd h t
  omega

theorem hyperplane_iff (ha : SymSq.Fixed.Has A L) (hm : n = m+1) :
    (∀ D : Projection m 2, Cut A D) ↔ Thin L := by
  refine ⟨fun h ↦ ?_,fun ht ↦ every_cut ha ht (by omega)⟩
  obtain ⟨D,hd⟩ := away_direction (rootsOf L) (0 : Projection m 2)
  obtain ⟨t,ht⟩ := hd.exists
  exact (witness_iff ha hm ht).mp (h _)

end FiniteHilbert.Segre.Compression
