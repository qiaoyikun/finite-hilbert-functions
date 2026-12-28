import FiniteHilbert.FixedDimension
import FiniteHilbert.CorrespondenceDimension
import FiniteHilbert.FiberThresholds

/-!
# Removing the orbit dimension on a constructible family

On a constructible family of classes of one orbit dimension the
dimension of its invariant codes is the excess in the law dimension.
This comparison is geometric and includes the empty family.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters FiniteHilbert.Presentation
namespace FiniteHilbert.Moduli

variable {H : HF} {S : Set (Classes H)} {j : ℕ}

theorem Constructible.remove_orbit (hc : Constructible S) (hj : S ⊆ stratum H j) (m : ℕ) :
    natDim m ≤ affineDim (code '' S) ↔ natDim (j + m) ≤ lawDim (laws S) := by
  obtain ⟨K,hK,h⟩ := hc.countable_base
  constructor
  · intro ht
    obtain ⟨a,ha,hm⟩ := (h.code_dimension hc m).mp ht
    have hd := h.table_bound hc ha
    rwa [tableMax,hm,show orbitDimension a = j from hj ha,Nat.add_comm] at hd
  intro ht
  obtain ⟨a,ha,hd⟩ := (h.dim_iff hc _).mp ht
  rw [tableMax,show orbitDimension a = j from hj ha,Nat.add_comm (count K a)] at hd
  exact (natDim_le_natDim.mpr (Nat.le_of_add_le_add_left hd)).trans
    ((h.code_dimension hc _).mpr ⟨a,ha,rfl⟩)

theorem constructible_code_test {T : Set (Coordinates H)} (ht : ConstructibleSet T) :
    Constructible (code ⁻¹' T) := by
  rw [← code_constructible_iff,Set.image_preimage_eq_inter_range]
  exact ht.inter (code_range H)

end FiniteHilbert.Moduli
