import FiniteHilbert.LongScalarLevels
import FiniteHilbert.LongScalarConjugation

/-!
# Varying the length of the scalar tail

Transport the same tuple. Both the order and the affine equivalence
test are independent of the exponent of the final power.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

variable {f : ℕ} (hd : 2 ≤ d) (he : d < e) (hf : d < f)

def transfer (a : Classes (hilbert d e)) : Classes (hilbert d f) :=
  point hd hf.le ((onto hd he.le a).choose)

theorem transfer_point (t : ScalarTail.Coeff) :
    transfer hd he hf (point hd he.le t) = point hd hf.le t := by
  exact (point_iff_affine hd hf).mpr ((point_iff_affine hd he).mp
    (onto hd he.le (point hd he.le t)).choose_spec)

theorem round_trip (a : Classes (hilbert d e)) :
    transfer hd hf he (transfer hd he hf a) = a := by
  obtain ⟨t,rfl⟩ := onto hd he.le a
  rw [transfer_point,transfer_point]

theorem transfer_origin : transfer hd he hf (origin hd he.le) = origin hd hf.le :=
  transfer_point hd he hf _

theorem transfer_algebra (u : Vec r) :
    transfer hd he hf (algebra hd he.le u) = algebra hd hf.le u :=
  transfer_point hd he hf _

theorem transfer_mono (j : ℕ) :
    transfer hd he hf (monoClass hd he.le j) = monoClass hd hf.le j :=
  transfer_point hd he hf _

theorem transfer_monotone : Monotone (transfer hd he hf) := by
  intro a b hab
  rcases normal hd he b with rfl|⟨r,hr,u,rfl⟩
  · rw [(le_origin hd he).mp hab]
  rw [transfer_algebra]
  rcases (le_algebra hd he hr).mp hab with rfl|rfl|rfl|⟨j,hj,rfl⟩
  · rw [transfer_algebra]
  · rw [transfer_origin]
    exact least hd hf _
  · rw [transfer_mono]
    exact constant_le hd hf hr u
  rw [transfer_mono]
  exact exponent_le hd hf hr hj

def orderIso : Classes (hilbert d e) ≃o Classes (hilbert d f) where
  toFun := transfer hd he hf
  invFun := transfer hd hf he
  left_inv := round_trip hd he hf
  right_inv := round_trip hd hf he
  map_rel_iff' := by
    intro a b
    change transfer hd he hf a ≤ transfer hd he hf b ↔ a ≤ b
    refine ⟨fun h ↦ ?_,fun h ↦ transfer_monotone hd he hf h⟩
    simpa only [round_trip] using transfer_monotone hd hf he h

theorem twist_transfer (σ : ℂ ≃+* ℂ) (a : Classes (hilbert d e)) :
    orderIso hd he hf (Parameters.twistOrder σ _ a) =
      Parameters.twistOrder σ _ (orderIso hd he hf a) := by
  obtain ⟨t,rfl⟩ := onto hd he.le a
  change transfer hd he hf _ = Parameters.twistOrder _ _ (transfer hd he hf _)
  rw [twist_point,transfer_point,transfer_point,twist_point]

end FiniteHilbert.LongScalar
