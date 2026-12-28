import FiniteHilbert.SmallPencilIdeals
import FiniteHilbert.PaddedFamily
import FiniteHilbert.ConstructibleClasses

/-! Determine the size of each cyclic ideal, retaining a shared family of covers. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {x y : Classes [1,n,2]}
open SingularPencil

theorem boundary_arrows (hx : Represents L x) (ht : Thin L) (hn : 5 ≤ n) :
    ∃ b : Classes [1,n,2], Nonempty ({y : Classes [1,n,2] //
      y ∈ locus n ∩ Set.Iio x ∧ Arrow y b} ≃ ℂ) := by
  obtain ⟨b,f,h⟩ := padded_family hn
  refine ⟨b,Moduli.continuum_of_subset (T := Set.range f) ?_
    ⟨(Equiv.ofInjective f f.injective).symm⟩⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨(h t).1 hx ht,(h t).2.2⟩

theorem boundary_continuum (hx : Represents L x) (ht : Thin L) (hn : 5 ≤ n) :
    Nonempty (↥(locus n ∩ Set.Iio x) ≃ ℂ) := by
  obtain ⟨b,h⟩ := boundary_arrows hx ht hn
  exact Moduli.continuum_of_subset (fun _ ha ↦ ha.1) h

theorem ideal_finite_iff (hx : Represents L x) (ht : Thin L) :
    (Set.Iic x).Finite ↔ n ≤ 4 := by
  refine ⟨fun h ↦ ?_,fun hn ↦ small_ideal hn x⟩
  by_contra! hn
  obtain ⟨e⟩ := boundary_continuum hx ht hn
  have hf := h.subset (show locus n ∩ Set.Iio x ⊆ Set.Iic x from fun _ ha ↦ (Set.mem_Iio.mp ha.2).le)
  letI := hf.to_subtype
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ)) (Finite.of_equiv _ e)

end FiniteHilbert.Segre.Compression
