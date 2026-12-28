import FiniteHilbert.CubicEquation

/-!
# A second-order relation on the diagonals of a table

Once shorter diagonals vanish, each new diagonal has zero second
differences after alternating the signs. Zero values at the two
ends force the entire diagonal to vanish.
-/
namespace FiniteHilbert.Terminal.Quadrics

variable {P : ℕ → ℕ → ℂ}

def DiagonalRule (P : ℕ → ℕ → ℂ) : Prop :=
  ∀ i j, P i j = 0 → P (i+1) j = 0 → P i (j+1) = 0 →
    P (i+2) j + 2 * P (i+1) (j+1) + P i (j+2) = 0

theorem diagonal_step (hp : DiagonalRule P) (hz : ∀ j, P 0 j = 0)
    {n : ℕ} (hl : ∀ i j, i+j < n → P i j = 0)
    (i j : ℕ) (he : i+j+1 = n) :
    (i : ℂ) * P (i+1) j + ((i : ℂ)+1) * P i (j+1) = 0 := by
  induction i generalizing j with
  | zero => simp [hz]
  | succ i ih =>
    have hr := hp i j (hl _ _ (by omega)) (hl _ _ (by omega)) (hl _ _ (by omega))
    have hi := ih (j+1) (by omega)
    rw [Nat.cast_succ]
    linear_combination ((i : ℂ)+1)*hr - hi

theorem table_zero (hp : DiagonalRule P) (hz : ∀ j, P 0 j = 0) (hv : ∀ i, P i 0 = 0) :
    ∀ i j, P i j = 0 := by
  suffices hh : ∀ n i j, i+j = n → P i j = 0 from fun i j ↦ hh _ i j rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j
    induction j generalizing i with
    | zero => exact fun _ ↦ hv i
    | succ j hj =>
      intro he
      have hr := diagonal_step hp hz (n := n)
        (fun a b h ↦ ih (a+b) h _ _ rfl) i j (by omega)
      rw [hj (i+1) (by omega),mul_zero,zero_add] at hr
      exact (mul_eq_zero.mp hr).resolve_left (by
        rw [← Nat.cast_succ]
        exact_mod_cast Nat.succ_ne_zero i)

end FiniteHilbert.Terminal.Quadrics
