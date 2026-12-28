import FiniteHilbert.SmithAlternating
import Mathlib.LinearAlgebra.Determinant

/-! Maximal minors attain the index on a Smith basis. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

variable {L : Submodule K[X] (Col K n)} {j : ℕ}

theorem Cutoff.attained (h : Cutoff L j) :
    ∃ u : Fin n → Col K n, (∀ i, u i ∈ L) ∧
      Associated (Matrix.of u).det (X ^ finrank K (Col K n ⧸ L)) := by
  let b := Pi.basisFun K[X] (Fin n)
  let B := Submodule.smithNormalFormTopBasis b h.rank
  let C := Submodule.smithNormalFormBotBasis b h.rank
  let d := Submodule.smithNormalFormCoeffs b h.rank
  refine ⟨fun i ↦ C i,fun i ↦ (C i).property,?_⟩
  change Associated (Matrix.detRowAlternating (fun i ↦ (C i : Col K n))) _
  rw [← Pi.basisFun_det]
  have hd : ∀ i, (C i : Col K n) = d i • B i := Submodule.smithNormalFormBotBasis_def b h.rank
  have he : b.det (fun i ↦ d i • B i) = (∏ i, d i) • b.det B :=
    b.det.toMultilinearMap.map_smul_univ d B
  simp_rw [hd]
  rw [he,smul_eq_mul]
  have ha := Associated.mul_left (∏ i, d i) (associated_one_iff_isUnit.mpr (b.isUnit_det B))
  rw [mul_one] at ha
  exact ha.trans (h.product b)

theorem Cutoff.full_iff (h : Cutoff L j) (r : ℕ) :
    (∀ u : Fin n → Col K n, (∀ i, u i ∈ L) → X^r ∣ (Matrix.of u).det) ↔
      r ≤ finrank K (Col K n ⧸ L) := by
  constructor
  · intro hd
    obtain ⟨u,hu,ha⟩ := h.attained
    have hr := natDegree_le_of_dvd (ha.dvd_iff_dvd_right.mp (hd u hu))
      (pow_ne_zero _ X_ne_zero)
    simpa using hr
  intro hr u hu
  have hh := h.weighted Matrix.detRowAlternating u hu
  rw [Nat.sub_self,mul_zero,pow_zero,one_mul] at hh
  exact (pow_dvd_pow X hr).trans hh

end FiniteHilbert.PencilIndex
