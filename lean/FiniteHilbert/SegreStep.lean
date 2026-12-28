import FiniteHilbert.SegreUnique

/-! One nilpotent block on the standard coordinates, including dimension zero. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {m : ℕ}

def step (K : Type*) [Field K] (m : ℕ) : End K (Fin m → K) where
  toFun x i := if h : i.val+1 < m then x ⟨i.val+1,h⟩ else 0
  map_add' := by intros; funext i; simp [Pi.add_apply]; split <;> simp
  map_smul' := by intros; funext i; simp [Pi.smul_apply]

theorem step_power (x : Fin m → K) (j : ℕ) (i : Fin m) :
    (step K m ^ j) x i = if h : i.val+j < m then x ⟨i.val+j,h⟩ else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',End.mul_apply]
    change (if h : i.val+1 < m then (step K m ^ j) x ⟨i.val+1,h⟩ else 0) = _
    by_cases hi : i.val+1 < m
    · rw [dif_pos hi,ih]
      simp only [Nat.add_assoc,add_comm 1 j]
    rw [dif_neg hi,dif_neg (by omega)]

theorem step_nil (x : Fin m → K) : (step K m ^ m) x = 0 := by
  funext i
  rw [step_power,dif_neg (by omega)]
  rfl

theorem ker_step (x : Fin m → K) (j : ℕ) :
    x ∈ ker (step K m ^ j) ↔ ∀ i : Fin m, j ≤ i.val → x i = 0 := by
  rw [mem_ker]
  constructor
  · intro h i hi
    let k : Fin m := ⟨i.val-j,by omega⟩
    have he : k.val+j = i.val := Nat.sub_add_cancel hi
    have hk : k.val+j < m := he ▸ i.isLt
    have hh := congrFun h k
    rw [step_power,dif_pos hk,show (⟨k.val+j,hk⟩ : Fin m) = i from Fin.ext he] at hh
    exact hh
  intro h
  funext i
  rw [step_power]
  split
  · exact h _ (Nat.le_add_left _ _)
  rfl

def truncate (K : Type*) [Field K] (m j : ℕ) :
    ker (step K m ^ j) →ₗ[K] (Fin (min j m) → K) where
  toFun x i := x.val ⟨i.val,lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem step_nullity (K : Type*) [Field K] (m j : ℕ) :
    finrank K (ker (step K m ^ j)) = min j m := by
  have hf : Function.Bijective (truncate K m j) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply Subtype.ext
      funext i
      by_cases hi : j ≤ i.val
      · exact (ker_step _ _).mp x.property i hi
      exact congrFun hx ⟨i.val,by omega⟩
    intro y
    let x : Fin m → K := fun i ↦ if h : i.val < min j m then y ⟨i.val,h⟩ else 0
    have hx : x ∈ ker (step K m ^ j) :=
      (ker_step _ _).mpr fun i hi ↦ dif_neg (by omega)
    refine ⟨⟨x,hx⟩,?_⟩
    funext i
    exact dif_pos i.isLt
  simpa using (LinearEquiv.ofBijective _ hf).finrank_eq

end FiniteHilbert.Segre
