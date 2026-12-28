import FiniteHilbert.IsomIncidence
import FiniteHilbert.DerivationDimension

/-!
# Dimension of a nonempty space of isomorphisms

The two independent calculations of orbit dimension identify the
dimension of the stabilizer with that of the derivation space.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LawIsom

variable {d : ℕ} {b c : Law d}

theorem stabilizer_dimension (b : Law d) :
    affineDim (stabilizer b) = natDim (derivationDim b) := by
  obtain ⟨m,hm⟩ := Fibers.affine_nat (stabilizer_nonempty b)
  have h := orbit_stabilizer b
  rw [orbit_rank,hm,← natDim_add] at h
  exact hm.trans (congrArg natDim (Nat.add_left_cancel
    ((natDim_injective h).trans (tangent_dimensions b).symm)))

theorem dimension (h : c ∈ lawOrbit b) :
    affineDim (space b c) = natDim (derivationDim b) :=
  (space_dim h).trans (stabilizer_dimension b)

theorem dimension_target (h : c ∈ lawOrbit b) :
    affineDim (space b c) = natDim (derivationDim c) := by
  have hb := orbit_rank c
  rw [lawOrbit_eq h, orbit_rank] at hb
  have he := natDim_injective hb
  have := tangent_dimensions b
  have := tangent_dimensions c
  rw [dimension h,show derivationDim b = derivationDim c by omega]

theorem class_stabilizer {H : HF} (a : Classes H)
    (b : Law (radicalDim H)) (h : b ∈ orbit a) :
    affineDim (stabilizer b) = natDim (derivations a) := by
  rw [derivations_eq a b h, stabilizer_dimension]

end FiniteHilbert.LawIsom
