import FiniteHilbert.CyclicEquivalences
import FiniteHilbert.CyclicAllCharts

/-! Transport the converses back from a regular chart. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision SymSq.Minors
variable {n k r m : ℕ} {A B : Projection n 2} {L M : Blocks ℂ}

theorem intrinsic_singular (hr : ¬SingularPencil.Singular A) :
    CyclicSystem A ↔ ∀ B : Projection n 2, SingularPencil.Singular B → SymSq.Fixed.Limit A B := by
  constructor
  · intro h B hb
    exact h.determinant.mpr ⟨0,(zero_smul _ _).trans ((singular_det B).mp hb).symm⟩
  intro h
  obtain ⟨w,hw⟩ := Minors.normalize hr
  obtain ⟨L,hl⟩ := Segre.record (op hw)
  have ha : SymSq.Fixed.Has (pull A LinearMap.id w.toLinearMap) L := ⟨hw,hl⟩
  refine ⟨w,L,ha,(singular_iff ha).mp fun B hb ↦ ?_⟩
  have hs := (SingularPencil.singular_iff.mp hb).pull LinearMap.id w.symm.toLinearMap
  have hh := (h _ (SingularPencil.singular_iff.mpr hs)).post w.toLinearMap
  simpa only [show pull (pull B LinearMap.id w.symm.toLinearMap) LinearMap.id w.toLinearMap =
    B from SymSq.Fixed.cancel_output B w.symm] using hh

theorem intrinsic_detector (hr : ¬SingularPencil.Singular A) :
    CyclicSystem A ↔ ∀ B : Projection n 2, SymSq.Fixed.Limit A B ↔
      ∃ c : ℂ, c • determinant A = determinant B :=
  ⟨fun h _ ↦ h.determinant,fun h ↦ (intrinsic_singular hr).mpr fun B hb ↦
    (h B).mpr ⟨0,(zero_smul _ _).trans ((singular_det B).mp hb).symm⟩⟩

theorem chart_iff (ha : SymSq.Fixed.Has A L) : CyclicSystem A ↔ Thin L := by
  have hr : ¬SingularPencil.Singular A := by
    rw [singular_det]
    exact fun he ↦ (regular_at A _).mp ha.choose (congrFun he _)
  exact (intrinsic_detector hr).trans (detector_iff ha)

end FiniteHilbert.Segre.Compression
