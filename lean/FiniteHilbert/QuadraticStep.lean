import FiniteHilbert.QuadraticRows

/-! Dimensions under adjoining an isolated or universal variable. -/

noncomputable section
open Finset
open scoped Classical
namespace FiniteHilbert.Monomial.Quadratic

variable {n : ℕ} (A : Shapes n)

/-- Number of zero rows for false, of full rows for true. -/
def twins (b : Bool) : ℕ :=
  ∑ i, if (∀ j, partner A i j ↔ b = true) then 1 else 0

theorem twins_le (b : Bool) : twins A b ≤ n := by
  rw [twins,sum_boole,Nat.cast_id]
  exact (card_le_univ _).trans (Fintype.card_fin n).le

theorem partner_comm (i j : Fin n) : partner A i j ↔ partner A j i := by
  rw [partner,partner,min_comm,max_comm]

@[simp] theorem shift_zero (i : Fin (n+1)) : ¬partner (shift A) 0 i := by
  intro h
  have h' : (0,i.val) ∈ (shift A).val := by simpa [partner] using h
  exact shift_not_mem A ((shift A).property.up h' le_rfl (by omega) (by omega) (by omega))

@[simp] theorem shift_zero' (i : Fin (n+1)) : ¬partner (shift A) i 0 :=
  mt (partner_comm _ _ _).mp (shift_zero A _)

@[simp] theorem shift_old (i j : Fin n) :
    partner (shift A) i.succ j.succ ↔ partner A i j := by
  let p := (min i.val j.val, max i.val j.val)
  have he : (min i.succ.val j.succ.val, max i.succ.val j.succ.val) = bump p :=
    Prod.ext (by simp [p,bump]) (by simp [p,bump])
  rw [partner,he]
  exact ⟨fun h ↦ by
    obtain ⟨q,hq,he⟩ := mem_image.mp h
    change p ∈ A.val
    exact bump_injective he ▸ hq,mem_image_of_mem bump⟩

@[simp] theorem extend_last (i : Fin (n+1)) : partner (extend A) (Fin.last n) i := by
  apply mem_union_right
  exact mem_column.mpr ⟨by simp,by simp; omega⟩

@[simp] theorem extend_last' (i : Fin (n+1)) : partner (extend A) i (Fin.last n) :=
  (partner_comm _ _ _).mpr (extend_last A _)

@[simp] theorem extend_old (i j : Fin n) :
    partner (extend A) i.castSucc j.castSucc ↔ partner A i j :=
  mem_extend A (max_lt i.isLt j.isLt)

@[simp] theorem twins_shift (b : Bool) :
    twins (shift A) b = if b then 0 else twins A false + 1 := by
  rw [twins,Fin.sum_univ_succ]
  cases b <;> simp [Fin.forall_fin_succ,twins,add_comm]

@[simp] theorem twins_extend (b : Bool) :
    twins (extend A) b = if b then twins A true + 1 else 0 := by
  rw [twins,Fin.sum_univ_castSucc]
  cases b <;> simp [Fin.forall_fin_succ',twins]

theorem dimension_shift :
    flagDim (shift A) + twins A false = flagDim A + n := by
  rw [flagDim,Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,gain,Fin.exists_fin_succ,shift_zero,shift_zero',
    shift_old,not_true_eq_false,false_and,true_and,and_false,false_or,exists_false,
    if_false,zero_add,add_zero]
  rw [add_comm _ (∑ _ : Fin n, _),add_assoc]
  congr 1
  · unfold flagDim
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl
  rw [twins,← sum_add_distrib]
  trans ∑ _ : Fin n, (1:ℕ)
  · apply sum_congr rfl
    intro i _
    simp
    split <;> simp_all
  simp

theorem dimension_extend :
    flagDim (extend A) + twins A true = flagDim A + n := by
  rw [flagDim,Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc,gain,Fin.exists_fin_succ',extend_last,extend_last',
    extend_old,not_true_eq_false,false_and,and_true,or_false,exists_false,
    if_false,zero_add,add_zero,sum_const_zero]
  rw [sum_add_distrib,add_assoc]
  congr 1
  · unfold flagDim
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ if_congr Iff.rfl rfl rfl
  rw [twins,← sum_add_distrib]
  trans ∑ _ : Fin n, (1:ℕ)
  · apply sum_congr rfl
    intro i _
    simp
    split <;> simp_all
  simp

end FiniteHilbert.Monomial.Quadratic
