import FiniteHilbert.ScalarLift

/-!
# A parametrization of all order isomorphisms of long scalar diagrams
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

variable (q : vertices k n e ≃o vertices K n f)

abbrev Data (k K : Subfield ℂ) := Σ p : {p // Allowed n p}, Matching he hf k K p.val

def extract : Data he hf k K :=
  ⟨⟨action he hf q,restrict he hf q⟩,onCells he hf q⟩

def fromData (d : Data he hf k K) : vertices k n e ≃o vertices K n f :=
  lift he hf d.1.property d.2

theorem from_extract : fromData he hf (extract he hf q) = q := by
  apply OrderIso.ext
  funext x
  rcases levels he x with rfl|rfl|⟨i,hi,rfl⟩|⟨J,hx⟩
  · exact (remap_zero he hf _ (onCells he hf q)).trans (Projection.bottom_map he hf q).symm
  · exact (remap_constant he hf _ (onCells he hf q)).trans (first_map he hf q).symm
  · exact (remap_power he hf _ (onCells he hf q) hi).trans (map_power he hf q hi).symm
  exact remap_cell he hf _ (onCells he hf q) (J := J) ⟨_,hx⟩

theorem action_lift : action he hf (lift he hf hp m) = p := by
  ext i
  by_cases hi : Valid n i
  · exact (power_eq hf K (index_valid he hf _ hi) ((hp.valid _).mp hi)).mp
      ((map_index he hf (lift he hf hp m) hi).symm.trans (remap_power he hf hp m hi))
  exact ((counts he hf _).outside _ hi).trans (hp.outside hi).symm

theorem lift_cell (a : ↥(cell he k J)) : lift he hf hp m a.val = (m J a).val :=
  remap_cell he hf hp m a

theorem data_injective : Function.Injective (fromData he hf (k := k) (K := K)) := by
  rintro ⟨⟨p,hp⟩,m⟩ ⟨⟨p',hp'⟩,m'⟩ h
  change lift he hf hp m = lift he hf hp' m' at h
  have ht : p = p' := by rw [← action_lift he hf hp m,h,action_lift]
  subst p'
  have heq : m = m' := by
    funext J
    apply Equiv.ext
    intro a
    apply Subtype.ext
    rw [← lift_cell he hf hp m a,← lift_cell he hf hp' m' a,h]
  subst m'
  rfl

def allIsos (k K : Subfield ℂ) :
    (vertices k n e ≃o vertices K n f) ≃ Data he hf k K where
  toFun := extract he hf
  invFun := fromData he hf
  left_inv := from_extract he hf
  right_inv _ := data_injective he hf (from_extract he hf _)

end FiniteHilbert.LongScalar.Exact
