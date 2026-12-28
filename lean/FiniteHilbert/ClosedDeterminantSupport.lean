import FiniteHilbert.RelabelDeterminant
import FiniteHilbert.LawRatioLimits
import FiniteHilbert.TupleCoincidences

/-! Descend support bounds to the closure using the elementary symmetric coordinates. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
open Determinants
variable {S : Set (Law (m+2))}

def supportLaws (m k : ℕ) : Set (Law (m+2)) :=
  {z | ∃ B : Projection m 2, law B = z ∧
    ∀ (h : Regular (tensor B) first) {N : Blocks ℂ}, Records (op h) N → (rootsOf N).card ≤ k}

theorem support_limit (hm : 2 ≤ m) (hb : law B ∈ lawClosure (supportLaws m k))
    (h : Regular (tensor B) first) (hr : Records (op h) N) : (rootsOf N).card ≤ k := by
  obtain ⟨v,hv⟩ := roots_exist (n := m) (L := N) (hr.dim.trans (by simp [Vec]))
  obtain ⟨F,hF,he⟩ := elementary_read hm
  let S := {u : Vec m | BinaryForms.distinct u ≤ k}
  rw [root_support hr.pos hv]
  refine elementary_support (S := S) ?_ (fun _ h ↦ h)
  rw [← he h hr hv]
  refine law_ratio_limit hb hF (leading_poly _) (leading_iff.mpr h) ?_
  rintro _ ⟨A,rfl,ha⟩ hn
  let g := leading_iff.mp hn
  obtain ⟨M,hM⟩ := record (op g)
  obtain ⟨u,hu⟩ := roots_exist (n := m) (L := M) (hM.dim.trans (by simp [Vec]))
  refine ⟨u,?_,(he g hM hu).symm⟩
  have hh := ha g hM
  rw [root_support hM.pos hu] at hh
  exact hh

end FiniteHilbert.Segre.Kronecker
