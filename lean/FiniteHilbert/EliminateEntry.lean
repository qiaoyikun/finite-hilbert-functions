import FiniteHilbert.IntegralTable

/-! Eliminating one nonzero coordinate from an integer row. -/
namespace FiniteHilbert.IntegralTable

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def vector (z : Fin n → ℤ) : Entry (Fin n) :=
  (List.finRange n).flatMap fun i ↦ term (z i) i

theorem eval_vector (v : Fin n → V) (z : Fin n → ℤ) :
    eval v (vector z) = ∑ i, (z i : ℂ) • v i := by
  have hm (l : List (Fin n)) :
      eval v (l.flatMap fun i ↦ term (z i) i) =
        (l.map fun i ↦ (z i : ℂ) • v i).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  rw [vector,hm,← List.sum_toFinset _ (List.nodup_finRange n),List.toFinset_finRange]

def removeAt (z : Fin (n+1) → ℤ) (p i : Fin (n+1)) : Entry (Fin n) :=
  vector fun j ↦ if i = p then -z (p.succAbove j)
    else if p.succAbove j = i then z p else 0

noncomputable def others (z : Fin (n+1) → ℤ) (p : Fin (n+1))
    (v : Fin (n+1) → V) : Fin n → V :=
  fun j ↦ (z p : ℂ)⁻¹ • v (p.succAbove j)

theorem eval_removeAt (v : Fin (n+1) → V) (z : Fin (n+1) → ℤ) (p : Fin (n+1))
    (hp : (z p : ℂ) ≠ 0) (hr : ∑ i, (z i : ℂ) • v i = 0) (i : Fin (n+1)) :
    v i = eval (others z p v) (removeAt z p i) := by
  rw [removeAt,eval_vector]
  induction i using Fin.succAboveCases p
  · rw [Fin.sum_univ_succAbove _ p] at hr
    apply (smul_right_injective _ hp)
    dsimp only
    rw [Finset.smul_sum,eq_neg_of_add_eq_zero_left hr,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [ite_true,Int.cast_neg,neg_smul,smul_neg,others]
    rw [smul_comm (z p : ℂ),smul_inv_smul₀ hp]
  · rename_i j
    rw [Finset.sum_eq_single j]
    · simp [others,Fin.succAbove_ne,hp,smul_smul]
    · intro k _ hk
      simp [Fin.succAbove_ne,Fin.succAbove_right_injective.eq_iff,hk]
    simp

end FiniteHilbert.IntegralTable
