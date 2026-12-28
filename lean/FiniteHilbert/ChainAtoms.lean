import FiniteHilbert.SegrePairing
import HilbertModality.Laws

/-! Reverse the coordinates so the nilpotent step raises indices. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Deformation

variable {m p q h : ℕ} {t : ℂ}

def chainBasis (m : ℕ) : Basis (Fin m) ℂ (Vec m) :=
  (Pi.basisFun ℂ (Fin m)).reindex Fin.revPerm

def atom (m i : ℕ) : Vec m :=
  if hi : i < m then chainBasis m ⟨i,hi⟩ else 0

theorem chain_apply (i : Fin m) : chainBasis m i = Pi.single i.rev 1 := by
  simp [chainBasis,Basis.reindex_apply,Pi.basisFun_apply]

theorem atom_basis (i : Fin m) : atom m i.val = chainBasis m i := by
  simp [atom,i.isLt]

theorem atom_apply (i : ℕ) (j : Fin m) :
    atom m i j = if i + j.val + 1 = m then 1 else 0 := by
  by_cases hi : i < m
  · simp only [atom,dif_pos hi,chain_apply,Pi.single_apply,Fin.ext_iff,Fin.val_rev]
    split <;> split <;> first | rfl | omega
  rw [atom,dif_neg hi,if_neg (by omega)]
  rfl

theorem step_atom (m i : ℕ) : step ℂ m (atom m i) = atom m (i+1) := by
  funext j
  change (if hj : j.val+1 < m then atom m i ⟨j.val+1,hj⟩ else 0) = _
  split
  · simp only [atom_apply]
    rw [show i+(j.val+1)+1 = i+1+j.val+1 by omega]
  rw [atom_apply,if_neg (by omega)]

theorem power_atom (m i d : ℕ) : (step ℂ m ^ d) (atom m i) = atom m (i+d) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ',End.mul_apply,ih,step_atom,Nat.add_assoc]

end FiniteHilbert.Segre.Deformation
