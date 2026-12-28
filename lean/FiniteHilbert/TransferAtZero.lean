import FiniteHilbert.TransferFamily

/-! At zero the two target chains split with opposite signs. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

theorem long_zero (p s : ℕ) : longMoment p 0 s = delta (p-1) s := by
  simp [longMoment]

theorem cross_zero (hp : q < p) (s : ℕ) : crossMoment p q 0 s = 0 := by
  rw [crossMoment,zero_pow (by omega),zero_mul]

theorem short_zero (hp : q < p) (s : ℕ) : shortMoment p q 0 s = -delta (q+1) s := by
  by_cases he : s = q
  · subst s
    simp [shortMoment,delta,hp]
  rw [shortMoment,delta,if_neg (show s+1 ≠ q+1 by omega),neg_zero]
  split
  · rw [zero_pow (by omega),neg_zero]
  rfl

def splitForm (p q : ℕ) : Form (Target p q) :=
  sumForm (anti ℂ (p-1)) (-(anti ℂ (q+1)))

theorem split_entry (hp : q < p) (u : ℕ) (i j : Slots p q) :
    splitForm p q ((nilPair (p-1) (q+1) ^ u) (targetBasis p q i)) (targetBasis p q j) =
      entry p q 0 u i j := by
  cases i <;> cases j <;>
    simp only [nil_apply,splitForm,sum_apply,targetBasis,Basis.prod_apply_inl_fst,
      Basis.prod_apply_inl_snd,Basis.prod_apply_inr_fst,Basis.prod_apply_inr_snd,
      ← atom_basis,map_zero,power_atom,neg_apply,zero_apply,anti_atoms,neg_zero,
      add_zero,zero_add,Nat.add_right_comm _ u,entry,long_zero,cross_zero hp,short_zero hp]

theorem split_injective (p q : ℕ) : Function.Injective (splitForm p q) := by
  apply sum_injective (anti_injective _ _)
  intro x y he
  apply anti_injective ℂ (q+1)
  exact neg_injective he

theorem split_gram (hp : q < p) (u : ℕ) :
    gram (targetBasis p q) (entry p q 0 u) =
      (splitForm p q).comp (nilPair (p-1) (q+1) ^ u) := by
  apply form_ext (targetBasis p q)
  intro i j
  rw [gram_eval,comp_apply,split_entry hp]

end FiniteHilbert.Segre.Deformation
