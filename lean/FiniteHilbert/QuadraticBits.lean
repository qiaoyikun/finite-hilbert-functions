import FiniteHilbert.QuadraticStep

/-!
# A binary code for closed quadratic classes

The high bit comes first. A bit of weight i inserts the i-th variable
and selects the branch that contributes either zero or i quadrics.
-/

open HilbertModality Finset
namespace FiniteHilbert.Monomial.Quadratic

abbrev Bits (n : ℕ) := Fin n → Bool

def push {n : ℕ} (b : Bool) (u : Bits n) : Bits (n+1) :=
  Fin.cons b u

def weight : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | n+1, u => weight (Fin.tail u) + if u 0 then n+1 else 0

/-- Length of the initial run of the indicated colour, possibly zero. -/
def run (b : Bool) : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | _+1, u => if u 0 = b then run b (Fin.tail u) + 1 else 0

/-- Number of pairs of positions in a common run. -/
def ties : {n : ℕ} → Bits n → ℕ
  | 0, _ => 0
  | _+1, u => ties (Fin.tail u) + run (u 0) (Fin.tail u)

theorem bits_induction {P : ∀ {n}, Bits n → Prop}
    (nil : ∀ u : Bits 0, P u) (step : ∀ {n} (b : Bool) (u : Bits n), P u → P (push b u))
    {n : ℕ} (u : Bits n) : P u := by
  induction n with
  | zero => exact nil u
  | succ n ih =>
    have he : push (u 0) (Fin.tail u) = u := Fin.cons_self_tail _
    exact he ▸ step _ _ (ih (Fin.tail u))

theorem empty_unique (A : Shapes 0) : A.val = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ h
  exact (Nat.not_lt_zero j) (A.property.bounds h).2

noncomputable def shapes : ∀ n, Bits n ≃ Shapes n
  | 0 =>
    { toFun := fun _ ↦ ⟨∅,by simp,by simp⟩
      invFun := fun _ _ ↦ false
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun A ↦ Subtype.ext (empty_unique A).symm }
  | n+1 =>
    (Fin.consEquiv (fun _ ↦ Bool)).symm.trans <|
    (Equiv.boolProdEquivSum (Bits n)).trans <|
    (Equiv.sumCongr (shapes n) (shapes n)).trans (split n)

variable {n : ℕ} (u : Bits n) (b c : Bool)

@[simp] theorem weight_push : weight (push b u) = weight u + if b then n+1 else 0 := by
  simp [weight,push]

@[simp] theorem ties_push : ties (push b u) = ties u + run b u := by
  simp [ties,push]

@[simp] theorem run_push : run c (push b u) = if b = c then run c u + 1 else 0 := by
  simp [run,push]

@[simp] theorem shapes_zero : shapes (n+1) (push false u) = shift (shapes n u) := by
  change shapes (n+1) (Fin.consEquiv (fun _ ↦ Bool) (false,u)) = _
  rw [shapes,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

@[simp] theorem shapes_one : shapes (n+1) (push true u) = extend (shapes n u) := by
  change shapes (n+1) (Fin.consEquiv (fun _ ↦ Bool) (true,u)) = _
  rw [shapes,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem weight_eq : (shapes n u).val.card = weight u := by
  induction u using bits_induction with
  | nil u => rw [empty_unique,card_empty,weight]
  | step b u ih => cases b <;> simp [card_shift,card_extend,ih]

theorem weight_sum :
    weight u = ∑ i : Fin n, if u i then n-i.val else 0 := by
  induction u using bits_induction with
  | nil u => simp [weight]
  | @step n b u ih =>
    rw [weight_push,Fin.sum_univ_succ,ih,add_comm]
    simp [push]

theorem twin_count : twins (shapes n u) b = run b u := by
  induction u using bits_induction with
  | nil u => simp [twins,run]
  | step c u ih => cases c <;> cases b <;> simp_all

theorem dimension_formula : flagDim (shapes n u) + ties u = n.choose 2 := by
  induction u using bits_induction with
  | nil u => simp [flagDim,ties]
  | @step n b u ih =>
    rw [ties_push,← twin_count,Nat.choose_succ_succ' n 1,Nat.choose_one_right,show 1+1 = 2 from rfl]
    cases b
    · rw [shapes_zero]
      have := dimension_shift (shapes n u)
      omega
    rw [shapes_one]
    have := dimension_extend (shapes n u)
    omega

end FiniteHilbert.Monomial.Quadratic
