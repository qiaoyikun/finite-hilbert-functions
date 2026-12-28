import FiniteHilbert.SplitMinimalFrame
import FiniteHilbert.MinimalKernelFrame
import FiniteHilbert.KernelRowIndependence

/-! Split a canonical singular block from every entirely singular symmetric pair. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
variable {H : Projection r 2}

def SplitBlock (B : Projection n 2) (k : ℕ) (H : Projection r 2) : Prop :=
  SplitsOff B (nodes k) k H

theorem split_singular (hs : SingularPencil.Singular B) :
    ∃ (k r : ℕ) (H : Projection r 2),
      n = r + 2*k + 1 ∧ FreeRows B (nodes k) ∧ SplitBlock B k H := by
  obtain ⟨k,ξ,z,β,h,hf⟩ := minimal_frame hs
  obtain ⟨r,P,ι,π,hp⟩ := complement_exists h.injective h.onto h.kills
  exact ⟨k,r,pull B ι LinearMap.id,hp.dim,hf,h.split_off hf hp⟩

theorem SplitBlock.dim (h : SplitBlock B k H) : n = r + 2*k + 1 :=
  SplitsOff.dim h

theorem SplitBlock.smaller (h : SplitBlock B k H) : r < n := by
  have := h.dim
  omega

end FiniteHilbert.Segre.Compression
