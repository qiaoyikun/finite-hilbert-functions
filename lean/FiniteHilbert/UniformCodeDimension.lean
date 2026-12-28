import FiniteHilbert.CorrespondenceDimension

/-! Compute the dimension of a constructible family from its spectrum over countable bases. -/
noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Segre.Determinants

theorem dimension_of_spectrum {H : HF} {S : Set (Classes H)} {m : ℕ}
    (hc : Moduli.Constructible S)
    (hs : ∀ (k : Subfield ℂ) [Countable k] (r : ℕ), (∃ a ∈ S, count k a = r) ↔ r ≤ m) :
    affineDim (code '' S) = natDim m := by
  obtain ⟨k,hk,hf⟩ := hc.countable_base
  have eq (r : ℕ) := (hf.code_dimension hc r).trans (hs k r)
  have h := (eq m).mpr le_rfl
  obtain ⟨r,hr⟩ := Fibers.affine_nat (Fibers.nonempty_of_dim h)
  exact le_antisymm (hr.trans_le (natDim_le_natDim.mpr ((eq r).mp hr.ge))) h

theorem dimension_of_available {H : HF} {S : Set (Classes H)} {m : ℕ}
    (hc : Moduli.Constructible S)
    (hs : ∀ (k : Subfield ℂ) (r : ℕ), (∃ a ∈ S, count k a = r) ↔ r ≤ m ∧ Available k r) :
    affineDim (code '' S) = natDim m :=
  dimension_of_spectrum hc (fun k _ r ↦ (hs k r).trans (and_iff_left (available_countable k r)))

end FiniteHilbert.Segre.Determinants
