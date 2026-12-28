import FiniteHilbert.FamilyMax
import FiniteHilbert.FiberThresholds
import HilbertModality.FiniteTransport

/-!
# Modality from the top orbit dimension and finitely many smaller classes
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Presentation

variable {H : HF} {d m : ℕ}

theorem family_union (S T : Set (Classes H)) :
    familyDimension (S ∪ T) = max (familyDimension S) (familyDimension T) := by
  simp only [familyDimension,Set.preimage_union,Set.image_union,idealDim_union]

theorem family_mono {S T : Set (Classes H)} (hst : S ⊆ T) :
    familyDimension S ≤ familyDimension T :=
  idealDim_mono (Set.image_mono (Set.preimage_mono hst))

theorem top_full
    (he : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (hm : m ≤ d) (hb : ∀ x : Classes H, fiberDimension x ≤ m)
    (hf : {x : Classes H | fiberDimension x < m}.Finite) :
    (levelSet H m).Nonempty ∧ familyDimension (levelSet H m) = natDim d := by
  let S := {x : Classes H | fiberDimension x < m}
  have hu : S ∪ levelSet H m = Set.univ := by
    exact Set.eq_univ_of_forall fun x ↦ (hb x).lt_or_eq
  have hl : familyDimension S < natDim d := by
    rcases S.eq_empty_or_nonempty with hs|hs
    · simp [hs,familyDimension,natDim]
    obtain ⟨x,hx,_,hd⟩ := family_max hf hs
    rw [hd,← not_le,natDim_le_natDim]
    exact (lt_of_lt_of_le hx hm).not_ge
  rw [← hu,family_union] at he
  have ht : familyDimension (levelSet H m) = natDim d := by
    rcases max_choice (familyDimension S) (familyDimension (levelSet H m)) with h|h
    · exact (hl.ne (h.symm.trans he)).elim
    exact h.symm.trans he
  refine ⟨Set.nonempty_iff_ne_empty.mpr ?_,ht⟩
  intro hz
  simp [hz,familyDimension,natDim] at ht

theorem modality_finite_lower
    (he : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (hm : m ≤ d) (hb : ∀ x : Classes H, fiberDimension x ≤ m)
    (hf : {x : Classes H | fiberDimension x < m}.Finite) :
    ModalityExactly H (d-m) := by
  obtain ⟨hn,ht⟩ := top_full he hm hb hf
  constructor
  · rw [modality_levels]
    exact ⟨m,hn,by rw [Nat.add_sub_of_le hm,ht]⟩
  rw [modality_levels]
  rintro ⟨j,⟨x,hx⟩,hj⟩
  have hx' : fiberDimension x = j := hx
  rcases (hx' ▸ hb x : j ≤ m).lt_or_eq with hl|rfl
  · have hs : (levelSet H j).Finite :=
      hf.subset fun y hy ↦ (show fiberDimension y = j from hy).trans_lt hl
    rw [(family_at_max hs hx (fun y hy ↦ by
      rw [hx']; exact (show fiberDimension y = j from hy).le)).2,hx',natDim_le_natDim] at hj
    omega
  rw [ht,natDim_le_natDim] at hj
  omega

end FiniteHilbert.Presentation
