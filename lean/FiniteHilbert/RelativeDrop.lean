import FiniteHilbert.JointParameters
import FiniteHilbert.FixedDimension
import FiniteHilbert.HasseRelation
import FiniteHilbert.LocallyClosed

/-!
# Relative parameter bounds on every proper specialization

The count over the source's least algebraically closed field of
definition measures the new parameters, even if source parameters
are lost. Adding orbit dimension to the absolute count gives a
strictly monotone invariant.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H} (k : Subfield ℂ)

theorem boundary_fixed (a : Classes H) :
    FixedFamily (classField k a) ∅ (Set.Iio a) :=
  fun σ h _ hb ↦ lt_of_lt_of_eq ((twistOrder σ H).strictMono hb) h.classField_fixed

theorem relative_drop (h : b < a) :
    count (classField k a) b + orbitDimension b < orbitDimension a := by
  have hd := (boundary_fixed k a).table_bound
    ((strict_specialization_graph H).section_right a) (a := b) h
  have hl := (hd.trans_lt (law_boundary_dim a)).trans_eq (orbitDimension_spec a)
  exact lt_of_not_ge fun hn ↦ hl.not_ge (natDim_le_natDim.mpr hn)

theorem tableMax_strictMono (H : HF) : StrictMono (tableMax (H := H) k) := by
  intro b a h
  have := relative_drop k h
  have := count_le_joint k a b
  unfold tableMax
  omega

theorem tableMax_cover (h : b < a) (he : tableMax k b + 1 = tableMax k a) :
    Arrow a b := by
  refine ⟨h,fun z hz hz' ↦ ?_⟩
  have := tableMax_strictMono k H hz
  have := tableMax_strictMono k H hz'
  omega

theorem field_of_drop_one (h : b < a)
    (hd : orbitDimension b + 1 = orbitDimension a) : classField k b ≤ classField k a := by
  have := relative_drop k h
  exact (relative_zero_iff k a b).mp (by omega)

theorem tableMax_chain (f : ℕ → Classes H) (n : ℕ) (h : ∀ i < n, f i < f (i+1)) :
    tableMax k (f 0) + n ≤ tableMax k (f n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih fun i hi ↦ h i (by omega))
      (tableMax_strictMono k H (h n (by omega))))

end FiniteHilbert.Parameters
