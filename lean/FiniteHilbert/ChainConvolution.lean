import FiniteHilbert.ChainHankel

/-! A convolution against a single antidiagonal selects one coefficient. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

def shifted (p : ℕ) (z : ℕ → ℂ) (i : ℕ) : Vec p :=
  ∑ l : Fin p, z l.val • atom p (i+l.val)

theorem power_shifted (p : ℕ) (z : ℕ → ℂ) (i d : ℕ) :
    (step ℂ p ^ d) (shifted p z i) = shifted p z (i+d) := by
  simp only [shifted,map_sum,map_smul,power_atom,add_right_comm i _ d]

def conv (p : ℕ) (z a : ℕ → ℂ) (s : ℕ) : ℂ :=
  ∑ l : Fin p, z l.val * a (s+l.val)

theorem atom_shifted {a : ℕ → ℂ} (ha : ∀ s, p ≤ s → a s = 0)
    (z : ℕ → ℂ) (i j : ℕ) :
    hankel p a (atom p i) (shifted p z j) = conv p z a (i+j) := by
  simp only [shifted,map_sum,map_smul,hankel_atoms ha,smul_eq_mul,conv,Nat.add_assoc]

theorem shifted_left {a : ℕ → ℂ}
    (z : ℕ → ℂ) (i : ℕ) (y : Vec p) :
    hankel p a (shifted p z i) y =
      ∑ l : Fin p, z l.val * hankel p a (atom p (i+l.val)) y := by
  simp only [shifted,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem conv_delta (hm : m ≤ p) (z : ℕ → ℂ) (s : ℕ) :
    conv p z (delta m) s = if s < m then z (m-1-s) else 0 := by
  unfold conv
  by_cases h : s < m
  · let k : Fin p := ⟨m-1-s,by omega⟩
    rw [if_pos h,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [delta,if_pos (show s+k.val+1=m by dsimp [k]; omega),mul_one]
    intro l _ hl
    have hn : l.val ≠ k.val := fun e ↦ hl (Fin.ext e)
    dsimp [k] at hn
    rw [delta,if_neg (by omega),mul_zero]
  rw [if_neg h]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [delta,if_neg (by omega),mul_zero]

end FiniteHilbert.Segre.Deformation
