import FiniteHilbert.FibreInterpolation

/-!
# A finite array of coefficients for the decoding polynomials
-/

noncomputable section
open Polynomial
namespace FiniteHilbert.Codes

variable {N : ℕ} {κ : Type} [Fintype κ] {S : Set (κ → ℂ)}

/-- The entries are indexed by the powers themselves. -/
def fromCoeffs (c : Fin N → ℂ) : ℂ[X] := ∑ i, C (c i) * Polynomial.X ^ i.val

theorem coeff_fromCoeffs (c : Fin N → ℂ) (i : Fin N) :
    (fromCoeffs c).coeff i.val = c i := by
  rw [fromCoeffs,finset_sum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact (coeff_C_mul_X_pow _ _ _).trans (if_pos rfl)
  intro j _ hj
  exact (coeff_C_mul_X_pow _ _ _).trans (if_neg fun he ↦ hj (Fin.ext he.symm))

theorem coeff_fromCoeffs_above (c : Fin N → ℂ) {i : ℕ} (hi : N ≤ i) :
    (fromCoeffs c).coeff i = 0 := by
  rw [fromCoeffs,finset_sum_coeff]
  exact Finset.sum_eq_zero fun j _ ↦ (coeff_C_mul_X_pow _ _ _).trans
    (if_neg (ne_of_gt (j.isLt.trans_le hi)))

theorem fromCoeffs_eval (c : Fin N → ℂ) (t : ℂ) :
    eval t (fromCoeffs c) = ∑ i, c i * t ^ i.val := by
  simp only [fromCoeffs,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]

theorem fromCoeffs_eq (p : ℂ[X]) (hp : p.degree < (N : WithBot ℕ)) :
    fromCoeffs (fun i : Fin N ↦ p.coeff i.val) = p := by
  ext i
  by_cases h : i < N
  · exact coeff_fromCoeffs (fun j : Fin N ↦ p.coeff j.val) ⟨i,h⟩
  rw [coeff_fromCoeffs_above _ (le_of_not_gt h),(degree_lt_iff_coeff_zero _ _).mp hp _ (le_of_not_gt h)]

def interpolationList (h : S.Finite) (N : ℕ) (i : κ × Fin N) :=
  (interpolant h i.1).coeff i.2.val

theorem interpolationList_eq (h : S.Finite) (hb : S.ncard ≤ N) (j : κ) :
    fromCoeffs (fun i : Fin N ↦ interpolationList h N (j,i)) = interpolant h j :=
  fromCoeffs_eq _ ((interpolant_degree h j).trans_le (by exact_mod_cast hb))

theorem interpolationList_iff (h : S.Finite) (hb : S.ncard ≤ N) (c : κ × Fin N → ℂ) :
    c = interpolationList h N ↔
      (∀ p, S.ncard ≤ p.2.val → c p = 0) ∧
      ∀ x ∈ S, ∀ j, (∑ i : Fin N, c (j,i) * linear (first h) x ^ i.val) = x j := by
  constructor
  · rintro rfl
    refine ⟨fun p hp ↦ (degree_lt_iff_coeff_zero _ _).mp (interpolant_degree h p.1) _ hp,?_⟩
    intro x hx j
    rw [← fromCoeffs_eval,interpolationList_eq h hb]
    exact congrFun (recover_linear h hx) j
  rintro ⟨hz,he⟩
  funext ⟨j,i⟩
  let q (l : Fin N) := c (j,l)
  have hq : fromCoeffs q = interpolant h j := by
    rw [interpolant_iff,degree_lt_iff_coeff_zero]
    constructor
    · intro n hn
      by_cases hl : n < N
      · exact (coeff_fromCoeffs q ⟨n,hl⟩).trans (hz (j,⟨n,hl⟩) hn)
      exact coeff_fromCoeffs_above _ (le_of_not_gt hl)
    exact fun x hx ↦ (fromCoeffs_eval q _).trans (he x hx j)
  exact (coeff_fromCoeffs q i).symm.trans (congrArg (fun p : ℂ[X] ↦ p.coeff i.val) hq)

end FiniteHilbert.Codes
