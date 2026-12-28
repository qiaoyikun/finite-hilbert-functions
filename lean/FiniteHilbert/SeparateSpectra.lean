import FiniteHilbert.CyclicCoordinates

/-! Disjoint root sets give the coprimeness required for compression. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}

theorem separated_factor {t : ℂ} (h : t ∉ rootsOf M) :
    IsCoprime (Polynomial.X - Polynomial.C t) (poly M) := by
  obtain ⟨d,hd,he⟩ := row_factor M t
  rw [total_off h,pow_zero,one_mul] at hd
  rw [poly,hd]
  exact he.symm

theorem separated_poly (h : ∀ t ∈ rootsOf L, t ∉ rootsOf M) :
    IsCoprime (poly L) (poly M) := by
  induction L with
  | nil => exact isCoprime_one_left
  | cons z L ih =>
    obtain ⟨t,k⟩ := z
    have he : rootsOf ((t,k)::L) = insert t (rootsOf L) := by simp [rootsOf]
    rw [he] at h
    exact ((separated_factor (h t (Finset.mem_insert_self ..))).pow_left (m := k)).mul_left
      (ih (fun a ha ↦ h a (Finset.mem_insert_of_mem ha)))

theorem packed_support (L : Blocks ℂ) : rootsOf (pack L) = rootsOf L := by
  simp [rootsOf,pack,rowOf,Function.comp_def]

end FiniteHilbert.Segre.Compression
