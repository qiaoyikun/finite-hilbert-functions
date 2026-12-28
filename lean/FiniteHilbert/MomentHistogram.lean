import FiniteHilbert.MomentMarks
import FiniteHilbert.LongScalarMultiplicity

/-! Exact multiplicity counts in each monic chart from the gcd degrees. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

def System.layers (S : System d K) := degrees d (d+2) S.ascending

theorem split_leading (u : Fin d → ℂ) :
    LongScalar.split u = C (LongScalar.split u).leadingCoeff * LongScalar.split u := by
  rw [(LongScalar.split_monic u).leadingCoeff,map_one,one_mul]

theorem Represents.distinct (h : Represents φ S u) :
    gap S.layers 0 = BinaryForms.distinct u :=
  LongScalar.distinct_read h.ascending (LongScalar.split_ne u) (split_leading u)

theorem Represents.histogram (h : Represents φ S u) (hj : 0 < j) (hd : j ≤ d) :
    Dense.blocks S.layers j =
      ((BinaryForms.support u).filter (fun z ↦ (Finset.univ.filter fun i ↦ u i = z).card = j)).card := by
  rw [System.layers,blocks_eq h.ascending (LongScalar.split_ne u) hj hd,LongScalar.support_roots]
  congr 1
  apply Finset.filter_congr
  intro z hz
  obtain ⟨i,rfl⟩ := mem_support.mp hz
  rw [LongScalar.multiplicity_list]
  rfl

theorem Represents.occurs (h : Represents φ S u) (hj : 0 < j) (hd : j ≤ d) :
    0 < Dense.blocks S.layers j ↔ ∃ i, mult u i = j :=
  LongScalar.size_read h.ascending (LongScalar.split_ne u) (split_leading u) hj hd

theorem distinct_neg (u : Fin d → ℂ) : distinct (-u) = distinct u := by
  have he : BinaryForms.support (-u) = (BinaryForms.support u).image (fun z ↦ -z) := by
    rw [BinaryForms.support,BinaryForms.support,Finset.image_image]
    rfl
  rw [distinct,he,Finset.card_image_of_injective _ neg_injective]
  rfl

theorem sizes_neg (u : Fin d → ℂ) : sizes (-u) = sizes u := by
  ext t
  simp [minor,mult,BinaryForms.block]

end FiniteHilbert.Moments
