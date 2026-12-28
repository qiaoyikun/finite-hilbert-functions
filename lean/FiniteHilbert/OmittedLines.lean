import FiniteHilbert.DiagonalHyperplane

/-!
# A diagonal difference determines the missing off-diagonal entries
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}


theorem row_rigid (hn : 3 ≤ n) {v : Vec n} {i : Fin n}
    (hv : ∀ j, j ≠ i → SymSq.dual n v (1 - basisVector j) = v i) :
    v = v i • basisVector i := by
  let b := SymSq.dual n v 1 - v i
  have hh (j) (hj : j ≠ i) : v j = b := by
    have he := hv j hj
    rw [map_sub,SymSq.dual_symm v (basisVector j),SymSq.dual_basis] at he
    unfold b
    linear_combination -he
  have form (j) : v j = (if j = i then v i - b else 0) + b := by
    by_cases hj : j = i
    · simp [hj]
    simp [hj,hh j hj]
  have hr : SymSq.dual n v 1 = v i - b + n • b := by
    rw [dot_sum]
    simp only [Pi.one_apply,mul_one]
    conv_lhs => enter [2,j]; rw [form j]
    simp [Finset.sum_add_distrib]
  have hb : ((n : ℂ) - 2) * b = 0 := by
    rw [nsmul_eq_mul] at hr
    have he : SymSq.dual n v 1 - v i = b := rfl
    linear_combination -hr + he
  have hz : b = 0 := (mul_eq_zero.mp hb).resolve_left (sub_ne_zero.mpr (by
    exact_mod_cast (show n ≠ 2 by omega)))
  funext j
  rw [form j,hz]
  simp [axis_delta]

variable (T : Fin (embDim H) → Vec (embDim H))

theorem equal_entries (i j : Fin (embDim H))
    (hx : variation hd (basisVector i - basisVector j) T ∈ LinearMap.ker (omission H)) :
    T i i = T j j := by
  have h := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  change (∑ k, sample (H := H) (basisVector k)) (variation hd _ T) = 0 at h
  simp only [LinearMap.sum_apply,axis_variation,Pi.sub_apply,axis_delta,sub_mul,ite_mul,
    one_mul,zero_mul,Finset.sum_sub_distrib] at h
  simpa [sub_eq_zero] using h

theorem omitted_entry (i j : Fin (embDim H)) (hj : j ≠ i)
    (hx : variation hd (basisVector i - basisVector j) T ∈ LinearMap.ker (omission H)) :
    SymSq.dual _ (T i) (1 - basisVector j) = T i i := by
  have h := congrArg (fun z ↦ z.2 j) (LinearMap.mem_ker.mp hx)
  change sample (1 - basisVector j) (variation hd _ T) +
    sample (basisVector j) (variation hd _ T) = 0 at h
  rw [variation_difference,axis_variation] at h
  simp [axis_delta,hj,hj.symm,zero_pow (by omega : lastDegree H-1 ≠ 0)] at h
  rw [equal_entries hd T i j hx]
  exact eq_of_sub_eq_zero (by rw [map_sub,sub_eq_add_neg _ (T j j)]; exact h)

end FiniteHilbert.Terminal
