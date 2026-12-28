import FiniteHilbert.IntegralTable
import FiniteHilbert.StretchedOrder

/-! # F2 in integral radical coordinates -/

open HilbertModality HilbertModality.Chain
namespace FiniteHilbert.Stretch
open IntegralTable

variable {n m s d : ℕ}

def productZ (r : ℕ) : Fin (s+1) ⊕ Fin m → Fin (s+1) ⊕ Fin m →
    Entry (Fin (s+1) ⊕ Fin m)
  | .inl i, .inl j =>
    if h : i.val + j.val + 1 ≤ s then atom (.inl ⟨i.val+j.val+1, by omega⟩) else []
  | .inr i, .inr j => if i = j ∧ j.val < r then atom (.inl (Fin.last s)) else []
  | _, _ => []

def tableZ (s : ℕ) (r : Fin n) : IntegralTable :=
  number (productZ (s := s) (m := n-1) r)

noncomputable def orderedBasis (g : Frame s m d) :
    Basis (Fin (s+1) ⊕ Fin m) ℂ (Vec d) :=
  ((Pi.basisFun ℂ (Fin (s+1))).prod (Pi.basisFun ℂ (Fin m))).map g

theorem productZ_correct (g : Frame s m d) (r : ℕ) (i j) :
    law g r (orderedBasis g i) (orderedBasis g j) =
      eval (orderedBasis g) (productZ r i j) := by
  cases i <;> cases j <;>
    simp only [orderedBasis, Basis.map_apply, Basis.prod_apply, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
      law_apply, map_zero, LinearMap.zero_apply, zero_smul, add_zero, zero_add, productZ]
  · rename_i i j
    simp only [table, Basis.constr_basis]
    by_cases h : i.val + j.val + 1 ≤ s <;>
      simp [h, unitVec]
  · simp
  · simp
  · rename_i i j
    rw [show Pi.basisFun ℂ (Fin m) j = basisVector j from Pi.basisFun_apply _ _ _, dotForm_basis]
    by_cases ht : j.val < r <;> by_cases h : i = j <;>
      simp [h, ht, Pi.single_apply, unitVec, Fin.last, eq_comm] <;> exact (map_zero g).symm

theorem tableZ_correct (hn : 1 ≤ n) (hs : 1 ≤ s) (r : Fin n) :
    (tableZ s r).Represents (diagram hn hs r) :=
  number_represents _ ⟨_, (frame_exists hn hs).choose_spec r⟩ _
    (productZ_correct _ _)

end FiniteHilbert.Stretch
