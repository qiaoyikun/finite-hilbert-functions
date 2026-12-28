import FiniteHilbert.FlowSystem

/-!
# Vector fields induced by linear maps

Only scalar matrices leave every hyperplane invariant. It suffices
to test the coordinates and their pairwise sums.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

def fieldMap (n : ℕ) : Square n →ₗ[ℂ] Derivation ℂ (Poly n) (Poly n) :=
  let g : Square n →ₗ[ℂ] (Fin n → Poly n) :=
    { toFun := fun T i ↦ linearForm (T i)
      map_add' := by
        intro T U
        funext i
        simp [linearForm,add_smul,Finset.sum_add_distrib]
      map_smul' := by
        intro c T
        funext i
        simp [linearForm,mul_smul,Finset.smul_sum] }
  (mkDerivationEquiv ℂ).toLinearMap.comp g

theorem field_X (T : Square n) (i : Fin n) :
    fieldMap n T (MvPolynomial.X i) = linearForm (T i) :=
  mkDerivation_X ℂ (fun j ↦ linearForm (T j)) i

theorem read_linear (x : Vec n) (i : Fin n) :
    aeval (basisVector i) (linearForm x) = x i := by
  simp [linearForm,basisVector,Pi.single_apply]

def Scalar (T : Square n) := ∃ c : ℂ, ∀ i, T i = c • basisVector i

theorem scalar_field {T : Square n}
    (h : ∀ L : Poly n, L.IsHomogeneous 1 → L ∣ fieldMap n T L) : Scalar T := by
  have hx (i : Fin n) : ∃ c : ℂ, linearForm (T i) = c • MvPolynomial.X i := by
    apply linear_dvd (isHomogeneous_X ℂ i) (linearForm_homogeneous _)
    rw [← field_X]
    exact h _ (isHomogeneous_X ℂ i)
  choose c hc using hx
  have hall (i j : Fin n) : c i = c j := by
    by_cases he : i = j
    · rw [he]
    have hl := (isHomogeneous_X ℂ i).add (isHomogeneous_X ℂ j)
    have hd := h _ hl
    rw [map_add,field_X,field_X] at hd
    obtain ⟨a,ha⟩ := linear_dvd hl
      ((linearForm_homogeneous _).add (linearForm_homogeneous _)) hd
    rw [hc,hc] at ha
    have hi := congrArg (aeval (basisVector i)) ha
    have hj := congrArg (aeval (basisVector j)) ha
    simp [basisVector,Pi.single_apply,he,Ne.symm he] at hi hj
    exact hi.trans hj.symm
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i⟩ := hn
    refine ⟨c i,fun j ↦ ?_⟩
    funext k
    rw [← read_linear (T j) k,hc,hall j i,map_smul,aeval_X]
    simp [basisVector,Pi.single_apply,eq_comm]
  exact ⟨0,fun i ↦ (hn ⟨i⟩).elim⟩

theorem field_dimension {T : Square n} (ht : ¬ Scalar T) (B : Square r)
    {d : ℕ} (hd : 0 < d) :
    finrank ℂ (solutions (fieldMap n T) B d) + r * monomialCount n (d-1) ≤
      r * monomialCount n d := by
  have h := mt (scalar_field (T := T)) ht
  push_neg at h
  obtain ⟨L,hl,hm⟩ := h
  have hn : L ≠ 0 := by
    rintro rfl
    simp at hm
  cases d with
  | zero => omega
  | succ m => exact solution_dimension hl hn hm B m

end FiniteHilbert.Terminal.Flow
