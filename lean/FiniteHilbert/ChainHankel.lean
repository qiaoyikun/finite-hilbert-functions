import FiniteHilbert.ChainAtoms
import FiniteHilbert.PresentedRatio

/-! Chain pairings are read off from a single sequence of moments. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

def delta (m s : ℕ) : ℂ := if s + 1 = m then 1 else 0

theorem anti_atoms (m i j : ℕ) :
    anti ℂ m (atom m i) (atom m j) = delta m (i+j) := by
  by_cases hi : i < m
  · rw [atom,dif_pos hi,chain_apply,anti_left,Fin.rev_rev,atom_apply]
    simp [delta,Nat.add_comm j i]
  rw [atom,dif_neg hi,map_zero,zero_apply,delta,if_neg (by omega)]

def hankel (m : ℕ) (a : ℕ → ℂ) : Form (Vec m) :=
  (chainBasis m).constr ℂ fun i ↦
    (chainBasis m).constr ℂ fun j ↦ a (i.val+j.val)

theorem hankel_atoms {a : ℕ → ℂ} (ha : ∀ s, m ≤ s → a s = 0) (i j : ℕ) :
    hankel m a (atom m i) (atom m j) = a (i+j) := by
  by_cases hi : i < m
  · by_cases hj : j < m
    · simp only [hankel,atom,dif_pos hi,dif_pos hj,Basis.constr_basis]
    simp only [atom,dif_neg hj,map_zero,ha (i+j) (by omega)]
  rw [atom,dif_neg hi,map_zero,zero_apply,ha _ (by omega)]

end FiniteHilbert.Segre.Deformation
