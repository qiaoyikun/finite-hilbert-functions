import FiniteHilbert.LongScalarTransport
import FiniteHilbert.FiniteFields

/-! Orbit dimensions shift by the extra length. Fields and counts are unchanged. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open FiniteHilbert.Presentation FiniteHilbert.Parameters
variable {f : ℕ} (hd : 2 ≤ d) (he : d < e) (hf : d < f)

theorem dimension_shift (a : Classes (hilbert d e)) :
    fiberDimension (orderIso hd he hf a) + e = fiberDimension a + f := by
  change fiberDimension (transfer hd he hf a) + e = _
  rcases strata hd he a with rfl|rfl|⟨j,hj,hr,rfl⟩|⟨r,u,hr,hu,rfl⟩
  · rw [transfer_origin,dim_zero hd he,dim_zero hd hf]
    omega
  · rw [transfer_mono,dim_constant hd he,dim_constant hd hf]
    omega
  · rw [transfer_mono,dim_mono hd he hj hr,dim_mono hd hf hj hr]
    omega
  rw [transfer_algebra,dim_many hd he hr hu,dim_many hd hf hr hu]
  omega

theorem moduli_shift (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    moduliField k (orderIso hd he hf a) = moduliField k a :=
  moduliField_of_injective (orderIso hd he hf).injective (fun σ _ ↦ twist_transfer hd he hf σ) a

theorem field_shift (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    classField k (orderIso hd he hf a) = classField k a :=
  field_eq_of_equivalence (orderIso hd he hf).toEquiv (fun σ _ ↦ twist_transfer hd he hf σ) a

theorem count_shift (k : Subfield ℂ) (a : Classes (hilbert d e)) :
    count k (orderIso hd he hf a) = count k a :=
  count_eq_of_field (field_shift hd he hf k a)

end FiniteHilbert.LongScalar
