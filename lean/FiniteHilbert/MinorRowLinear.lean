import FiniteHilbert.OperatorRowSpace

/-! Changing one input vector gives a linear map to the polynomial ring. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}
variable {k : ℕ} {T : Op K n}

def relMap (T : Op K n) : (Fin n → K) →ₗ[K] Col K n where
  toFun := relation T
  map_add' x y := by simp [relation,smul_add]; abel
  map_smul' c x := by simp [relation,smul_sub,smul_comm (X : K[X]) c]

def arrange (T : Op K n) (l : Fin k → Cov K n) :
    (Fin n → K) →ₗ[K] Col K k :=
  (LinearMap.pi fun j ↦ (extend (l j)).restrictScalars K).comp (relMap T)

theorem linear_row (T : Op K n) (v : Fin k → Fin n → K)
    (l : Fin k → Cov K n) (i : Fin k) :
    ∃ f : (Fin n → K) →ₗ[K] K[X], ∀ x, f x = operatorMinor T (Function.update v i x) l := by
  let a := arrange T l
  let f := Matrix.detRowAlternating.toMultilinearMap.toLinearMap (a ∘ v) i
  refine ⟨(f.restrictScalars K).comp a,fun x ↦ ?_⟩
  have hh : Function.update (a ∘ v) i (a x) = a ∘ Function.update v i x := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  change Matrix.detRowAlternating (Function.update (a ∘ v) i (a x)) = _
  rw [hh]
  rfl

end FiniteHilbert.PencilIndex
