import HilbertModality.OneOutput

/-!
# Organizing diagonal quadratic forms by rank

The companion's normal forms use Boolean masks. A permutation takes every mask
to an initial segment, so only the size of the support is needed.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {m : ℕ}

def firstMask (m r : ℕ) : Fin m → Bool := fun i ↦ decide (i.val < r)

theorem permute_mask (w : Fin m → Bool) :
    ∃ (r : Fin (m+1)) (σ : Equiv.Perm (Fin m)), ∀ i, w (σ i) = firstMask m r i := by
  classical
  let P := fun i ↦ w i = true
  let r := Fintype.card {i // P i}
  have hr : r ≤ m := (Fintype.card_subtype_le P).trans_eq (Fintype.card_fin m)
  let Q := fun i : Fin m ↦ i.val < r
  let f : {i // Q i} ≃ Fin r :=
    ⟨fun i ↦ ⟨i.val, i.property⟩, fun j ↦ ⟨j.castLE hr, j.isLt⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e : {i // Q i} ≃ {i // P i} := f.trans (Fintype.equivFin _).symm
  refine ⟨⟨r, Nat.lt_succ_of_le hr⟩, e.extendSubtype, fun i ↦ ?_⟩
  change w (e.extendSubtype i) = decide (Q i)
  by_cases hi : Q i
  · rw [decide_eq_true hi]
    exact e.extendSubtype_mem i hi
  rw [decide_eq_false hi, e.extendSubtype_apply_of_not_mem i hi]
  exact Bool.eq_false_iff.mpr (e.toCompl ⟨i, hi⟩).property

theorem permute_form (w : Fin m → Bool) :
    ∃ (r : Fin (m+1)) (g : Vec m ≃ₗ[ℂ] Vec m),
      ∀ v, OneOutput.form w (g v) = OneOutput.form (firstMask m r) v := by
  obtain ⟨r, σ, hσ⟩ := permute_mask w
  refine ⟨r, LinearEquiv.funCongrLeft ℂ ℂ σ.symm, fun v ↦ ?_⟩
  simp only [OneOutput.form, QuadraticMap.weightedSumSquares_apply]
  symm
  apply Fintype.sum_equiv σ
  intro i
  change _ = (if w (σ i) then (1 : ℂ) else 0) • (v (σ.symm (σ i)) * v (σ.symm (σ i)))
  rw [hσ, σ.symm_apply_apply]

/-- The support rank is allowed to be zero. -/
theorem diagonal_by_rank {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Q : QuadraticForm ℂ V) (h : Module.finrank ℂ V = m) :
    ∃ (r : Fin (m+1)) (g : Vec m ≃ₗ[ℂ] V),
      ∀ v, Q (g v) = OneOutput.form (firstMask m r) v := by
  obtain ⟨w, f, hf⟩ := OneOutput.diagonalize Q h
  obtain ⟨r, g, hg⟩ := permute_form w
  exact ⟨r, g.trans f, fun v ↦ (hf (g v)).trans (hg v)⟩

/-- The diagonal bilinear form with the first r coefficients equal to one. -/
def dotForm (m r : ℕ) : Vec m →ₗ[ℂ] Vec m →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun u v ↦ ∑ i : Fin m, if i.val < r then u i * v i else 0)
    (by intros; simp only [Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; split <;> simp)
    (by intros; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; split <;> simp [mul_left_comm])

theorem dotForm_apply (r : ℕ) (u v : Vec m) :
    dotForm m r u v = ∑ i, if i.val < r then u i * v i else 0 := rfl

theorem dotForm_sq (r : ℕ) (u : Vec m) :
    dotForm m r u u = OneOutput.form (firstMask m r) u := by
  rw [dotForm_apply, OneOutput.form, QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [firstMask, ite_smul]

theorem dotForm_symm (r : ℕ) (u v : Vec m) :
    dotForm m r u v = dotForm m r v u := by
  simp only [dotForm_apply, mul_comm]

theorem dotForm_basis (r : ℕ) (u : Vec m) (i : Fin m) :
    dotForm m r u (basisVector i) = if i.val < r then u i else 0 := by
  rw [dotForm_apply, Finset.sum_eq_single i]
  · simp [basisVector]
  · intro j _ hji
    simp [basisVector, Pi.single_apply, hji]
  · simp

end FiniteHilbert
