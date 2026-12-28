import FiniteHilbert.ScalarAddresses
import FiniteHilbert.ScalarPermutations

/-!
# Relabelling the powers and matching the fibres independently
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.LongScalar.Exact
open scoped Classical
open BinaryForms hiding bottom
open BinaryForms.Marked Projection
open Parameters Descent

variable {n e f r i j l : ℕ} {k K : Subfield ℂ} {J : Finset ℕ} {js : List ℕ}
variable (he : n+2 < e) (hf : n+2 < f) {x y : vertices k n e}
variable {p : Equiv.Perm ℕ}
open Presentation
variable {I : Finset ℕ}

variable (hp : Allowed n p) (m : Matching he hf k K p)


theorem Allowed.outside (hp : Allowed n p) (hi : ¬Valid n i) : p i = i := by
  rcases hp with rfl|⟨rfl,rfl⟩
  · rfl
  rw [Equiv.swap_apply_def]
  unfold Valid at hi
  split_ifs <;> omega

theorem Allowed.valid (hp : Allowed n p) (i : ℕ) : Valid n i ↔ Valid n (p i) := by
  by_cases hi : Valid n i
  · exact iff_of_true hi (by
      by_contra hn
      exact hn ((p.injective (hp.outside hn)).symm ▸ hi))
  rw [hp.outside hi]

def sets (p : Equiv.Perm ℕ) : Equiv.Perm (Finset ℕ) where
  toFun s := s.image p
  invFun s := s.image p.symm
  left_inv s := by simp [Finset.image_image,Function.comp_def]
  right_inv s := by simp [Finset.image_image,Function.comp_def]

def reindex (hp : Allowed n p) (m : Matching he hf k K p) :
    Address he k ≃ Address hf K :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (p.subtypeEquiv hp.valid)
    (Equiv.sigmaCongr (sets p) m))

def remap (hp : Allowed n p) (m : Matching he hf k K p) :
    vertices k n e ≃ vertices K n f :=
  (coordinates he k).symm.trans ((reindex he hf hp m).trans (coordinates hf K))

theorem remap_point (a : Address he k) :
    remap he hf hp m (point he a) = point hf (reindex he hf hp m a) := by
  change remap he hf hp m (coordinates he k a) = _
  rw [remap,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem remap_zero : remap he hf hp m (bottom he k) = bottom hf K :=
  remap_point he hf hp m (.inl false)

theorem remap_constant : remap he hf hp m (constantVertex he k) = constantVertex hf K :=
  remap_point he hf hp m (.inl true)

theorem remap_power (hi : Valid n i) : remap he hf hp m (power he k i) = power hf K (p i) :=
  remap_point he hf hp m (.inr (.inl ⟨i,hi⟩))

theorem remap_cell (a : ↥(cell he k J)) :
    remap he hf hp m a.val = (m J a).val :=
  remap_point he hf hp m (.inr (.inr ⟨J,a⟩))

end FiniteHilbert.LongScalar.Exact
