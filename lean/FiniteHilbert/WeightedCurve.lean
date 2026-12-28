import FiniteHilbert.Specialization

/-! Polynomial degenerations associated to a filtration by integral weights. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Weighted

variable {d : ℕ} (w : Fin d → ℕ) (β : Law d)

def Compatible : Prop :=
  ∀ i j k, lawCoordinates β (i,j,k) ≠ 0 → w i + w j ≤ w k

def curve (t : ℂ) : Law d :=
  lawOfCoordinates fun (i,j,k) ↦ t^(w k - (w i+w j)) * lawCoordinates β (i,j,k)

theorem curve_coord (t : ℂ) (i j k : Fin d) :
    lawCoordinates (curve w β t) (i,j,k) =
      t^(w k - (w i+w j)) * lawCoordinates β (i,j,k) := by
  rw [curve,lawCoordinates_lawOfCoordinates]

theorem polynomial : PolynomialCurve (curve w β) := by
  rintro ⟨i,j,k⟩
  exact ⟨Polynomial.X^(w k - (w i+w j)) * Polynomial.C (lawCoordinates β (i,j,k)),
    fun t ↦ by simp only [curve_coord,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C]⟩

def diagonal {t : ℂ} (ht : t ≠ 0) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ (t^w i) (pow_ne_zero _ ht)

theorem diagonal_apply {t : ℂ} (ht : t ≠ 0) (x : Vec d) (i : Fin d) :
    diagonal w ht x i = t^w i * x i := rfl

theorem diagonal_basis {t : ℂ} (ht : t ≠ 0) (i : Fin d) :
    diagonal w ht (basisVector i) = t^w i • basisVector i := by
  funext j
  by_cases h : j = i <;> simp [diagonal_apply,basisVector,Pi.single_apply,h]

theorem orbit_of_basis {α : Law d} (g : Vec d ≃ₗ[ℂ] Vec d)
    (h : ∀ i j, g (β (basisVector i) (basisVector j)) = α (g (basisVector i)) (g (basisVector j))) :
    α ∈ lawOrbit β := by
  let B := Pi.basisFun ℂ (Fin d)
  have hb (i j) : g (β (B i) (B j)) = α (g (B i)) (g (B j)) := by
    simpa only [B,Pi.basisFun_apply,basisVector] using h i j
  refine ⟨g,fun x y ↦ ?_⟩
  rw [← B.sum_repr x,← B.sum_repr y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum,hb]

theorem general (h : Compatible w β) {t : ℂ} (ht : t ≠ 0) : curve w β t ∈ lawOrbit β := by
  apply orbit_of_basis β (diagonal w ht)
  intro i j
  rw [diagonal_basis,diagonal_basis,map_smul,map_smul,LinearMap.smul_apply,smul_smul,
    ← pow_add,add_comm (w j) (w i)]
  funext k
  rw [diagonal_apply,Pi.smul_apply,smul_eq_mul]
  change t^w k * lawCoordinates β (i,j,k) =
    t^(w i+w j) * lawCoordinates (curve w β t) (i,j,k)
  rw [curve_coord]
  by_cases hz : lawCoordinates β (i,j,k) = 0
  · rw [hz,mul_zero,mul_zero,mul_zero]
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (h i j k hz)]

theorem degenerates (h : Compatible w β) : Degenerates β (curve w β 0) :=
  degenerates_of_curve (polynomial w β) (fun _ ht ↦ general w β h ht) rfl

theorem limit_coord (h : Compatible w β) (i j k : Fin d) :
    lawCoordinates (curve w β 0) (i,j,k) =
      if w i + w j = w k then lawCoordinates β (i,j,k) else 0 := by
  rw [curve_coord]
  by_cases hz : lawCoordinates β (i,j,k) = 0
  · simp [hz]
  rcases (h i j k hz).eq_or_lt with he|hl
  · simp [he]
  rw [if_neg hl.ne,zero_pow (by omega),zero_mul]

end FiniteHilbert.Weighted
