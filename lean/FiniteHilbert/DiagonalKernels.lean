import FiniteHilbert.SegreBlocks

/-! All positive shifted kernels of a diagonal operator, over any field. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
variable {K : Type*} [Field K] {n j : ℕ} {u : Fin n → K} {t : K}

def operator (u : Fin n → K) : End K (Fin n → K) := mulLeft K u

theorem power_apply (u x : Fin n → K) (t : K) (j : ℕ) (i : Fin n) :
    ((shift (operator u) t ^ j) x) i = (u i-t)^j*x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    change u i*((shift (operator u) t ^ j) x) i -
      t*((shift (operator u) t ^ j) x) i = _
    rw [ih,pow_succ']
    ring

def restrict (u : Fin n → K) (t : K) (j : ℕ) :
    ker (shift (operator u) t ^ j) →ₗ[K] ({i // u i = t} → K) where
  toFun x i := x.val i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem restrict_bijective (hj : 0 < j) (u : Fin n → K) (t : K) :
    Function.Bijective (restrict u t j) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x h
    refine Subtype.ext (funext fun i ↦ ?_)
    by_cases hi : u i = t
    · exact congrFun h ⟨i,hi⟩
    have hx := congrFun (mem_ker.mp x.property) i
    rw [power_apply] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hi))
  intro y
  let x (i : Fin n) := if he : u i = t then y ⟨i,he⟩ else 0
  have hx : x ∈ ker (shift (operator u) t ^ j) := by
    rw [mem_ker]
    funext i
    rw [power_apply]
    by_cases hi : u i = t <;> simp [x,hi,zero_pow hj.ne']
  exact ⟨⟨x,hx⟩,funext fun i ↦ by change x i.val = _; simp [x,i.property]⟩

theorem kernel_rank (hj : 0 < j) (u : Fin n → K) (t : K) :
    finrank K (ker (shift (operator u) t ^ j)) = Fintype.card {i // u i = t} := by
  rw [(LinearEquiv.ofBijective _ (restrict_bijective hj u t)).finrank_eq,finrank_pi]

end FiniteHilbert.Segre.Diagonal
