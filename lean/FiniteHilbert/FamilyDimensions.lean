import FiniteHilbert.ChartDimensions

/-!
# Dimensions under a bijection of classes with local polynomial lifts

The fixed offset between the dimensions of laws and presentations is
(d − n)d. Preservation of presentation-orbit dimensions thus implies
preservation of dimensions of all unions of presentation orbits.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {H K : HF}

theorem add_natDim_injective (m : ℕ) : Function.Injective (fun x : Dim ↦ x + natDim m) := by
  intro x y
  induction x using WithBot.recBotCoe <;> induction y using WithBot.recBotCoe
  · exact fun _ ↦ rfl
  · simp [natDim,← WithBot.coe_add]
  · simp [natDim,← WithBot.coe_add]
  · simp only [natDim,← WithBot.coe_add,WithBot.coe_eq_coe]
    exact fun h ↦ ENat.add_left_injective_of_ne_top (ENat.coe_ne_top m) h

namespace Presentation

def offset (H : HF) := (radicalDim H - embDim H) * radicalDim H

theorem offset_eq (H : HF) :
    offset H + embDim H * radicalDim H = (radicalDim H)^2 := by
  have hn : embDim H ≤ radicalDim H := by
    match H with
    | [] | [_] => exact le_rfl
    | _::n::L => exact Nat.le_add_right n L.sum
  rw [offset,← Nat.add_mul,Nat.sub_add_cancel hn,sq]

theorem orbit_shift (a : Classes H) :
    orbitDimension a = fiberDimension a + offset H := by
  apply Nat.add_right_cancel (m := embDim H * radicalDim H)
  rw [shift,add_assoc,offset_eq]

def familyDimension (S : Set (Classes H)) : Dim := idealDim H (Space.J '' (classOf ⁻¹' S))

theorem family_shift (S : Set (Classes H)) :
    lawDim (laws S) = familyDimension S + natDim (offset H) := by
  apply add_natDim_injective (embDim H * radicalDim H)
  dsimp only
  rw [dimension,add_assoc,← natDim_add,offset_eq]
  rfl

end Presentation

namespace Moduli
open Presentation

variable (e : Classes H ≃ Classes K)

theorem orbit_shift_of_fibers (he : ∀ a, fiberDimension (e a) = fiberDimension a)
    (a : Classes H) : orbitDimension (e a) + offset H = orbitDimension a + offset K := by
  rw [orbit_shift,orbit_shift,he,add_right_comm]

theorem law_family_shift (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (S : Set (Classes H)) :
    lawDim (laws S) + natDim (offset K) = lawDim (laws (e '' S)) + natDim (offset H) := by
  apply le_antisymm (hf.compare e.injective (orbit_shift_of_fibers e he) S)
  have hb (b) : fiberDimension (e.symm b) = fiberDimension b :=
    (he _).symm.trans (congrArg fiberDimension (e.apply_symm_apply b))
  have h := hg.compare e.symm.injective (orbit_shift_of_fibers e.symm hb) (e '' S)
  rwa [Set.image_image,show (fun a ↦ e.symm (e a)) = id from funext e.symm_apply_apply,
    Set.image_id] at h

theorem family_dimension_eq (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (S : Set (Classes H)) :
    familyDimension (e '' S) = familyDimension S := by
  have h := law_family_shift e hf hg he S
  rw [family_shift,family_shift,add_right_comm] at h
  exact (add_natDim_injective _ (add_natDim_injective _ h)).symm

theorem modality_iff (hf : LocallyPolynomial e) (hg : LocallyPolynomial e.symm)
    (he : ∀ a, fiberDimension (e a) = fiberDimension a) (k : ℕ) :
    ModalityAtLeast H k ↔ ModalityAtLeast K k := by
  have hb (b) : fiberDimension (e.symm b) = fiberDimension b :=
    (he _).symm.trans (congrArg fiberDimension (e.apply_symm_apply b))
  exact ⟨hf.modality e.injective (orbit_shift_of_fibers e he),
    hg.modality e.symm.injective (orbit_shift_of_fibers e.symm hb)⟩

end Moduli
end FiniteHilbert
