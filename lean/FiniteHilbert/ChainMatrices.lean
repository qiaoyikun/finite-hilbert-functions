import FiniteHilbert.MovingChains

/-! The same explicit table serves for the base and second form. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

abbrev Slots (p q : ℕ) := Fin (p-1) ⊕ Fin (q+1)

def entry (p q : ℕ) (t : ℂ) (u : ℕ) : Slots p q → Slots p q → ℂ
  | .inl i,.inl j => longMoment p t (i.val+j.val+u)
  | .inl i,.inr j => crossMoment p q t (i.val+j.val+u)
  | .inr i,.inl j => crossMoment p q t (i.val+j.val+u)
  | .inr i,.inr j => shortMoment p q t (i.val+j.val+u)

theorem entry_symm (p q : ℕ) (t : ℂ) (u : ℕ) (i j : Slots p q) :
    entry p q t u i j = entry p q t u j i := by
  cases i <;> cases j <;> simp only [entry,add_comm]

def moving (p q : ℕ) (t : ℂ) : Slots p q → Chains p q
  | .inl i => (atom p i.val,0)
  | .inr i => (shifted p (shear (p-q) t) i.val,atom q i.val)

theorem moving_entry (hq : q ≤ p) (ht : t ≠ 0) (u : ℕ) (i j : Slots p q) :
    original p q t ((nilPair p q ^ u) (moving p q t i)) (moving p q t j) =
      entry p q t u i j := by
  rw [nil_apply]
  cases i <;> cases j <;>
    simp only [moving,entry,power_atom,power_shifted,map_zero]
  · simp only [original,sum_apply,hankel_atoms (long_support p t),map_zero,zero_apply,
      add_zero,Nat.add_right_comm _ u]
  · simp only [original,sum_apply,atom_shifted (long_support p t),conv_long p q ht,map_zero,
      zero_apply,add_zero,Nat.add_right_comm _ u]
  · simp only [original,sum_apply,cross_left p q ht,map_zero,add_zero,Nat.add_right_comm _ u]
  rw [short_entry hq ht,Nat.add_right_comm _ u]

end FiniteHilbert.Segre.Deformation
