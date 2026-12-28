import FiniteHilbert.DenseReading

/-! One polynomial division step on arrays of field elements. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


/-- Store the bounded vector once so repeated reads cost constant time. -/
def save (n : ℕ) (a : ℕ → K) : Array K := Array.ofFn fun i : Fin (n+1) ↦ a i

def get (v : Array K) (i : ℕ) : K := v[i]?.getD 0

theorem get_save (a : ℕ → K) (hi : i ≤ n) : get (save n a) i = a i := by
  simp only [get,save,Array.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le hi),Option.getD_some]

theorem Reads.save (ha : Reads φ n a p) : Reads φ n (get (Dense.save n a)) p :=
  ⟨ha.bound,fun i hi ↦ by rw [get_save _ hi,ha.coeff _ hi]⟩

def eliminate (n r m : ℕ) (a b : ℕ → K) : Array K :=
  let c := a r / b m
  let k := r - m
  save n fun i ↦ a i - if k ≤ i then c * b (i-k) else 0

noncomputable def remainderStep (p q : ℂ[X]) : ℂ[X] :=
  p - X^(p.natDegree-q.natDegree) * (C (p.leadingCoeff / q.leadingCoeff) * q)

theorem step_coeff (p q : ℂ[X]) (i : ℕ) :
    (remainderStep p q).coeff i =
      p.coeff i - if p.natDegree-q.natDegree ≤ i then
        p.leadingCoeff / q.leadingCoeff * q.coeff (i-(p.natDegree-q.natDegree)) else 0 := by
  rw [remainderStep,coeff_sub,coeff_X_pow_mul',coeff_C_mul]

theorem step_vanish (hq : q ≠ 0) (he : q.natDegree ≤ p.natDegree)
    (hi : p.natDegree ≤ i) : (remainderStep p q).coeff i = 0 := by
  rw [step_coeff,if_pos (by omega)]
  rcases hi.eq_or_lt with rfl|hlt
  · rw [Nat.sub_sub_self he,← leadingCoeff,← leadingCoeff,
      div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hq),sub_self]
  rw [coeff_eq_zero_of_natDegree_lt hlt,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree <
    i - (p.natDegree-q.natDegree)),mul_zero,sub_zero]


theorem reads_eliminate (ha : Reads φ n a p) (hb : Reads φ n b q)
    (hq : q ≠ 0) (he : q.natDegree ≤ p.natDegree) :
    Reads φ n (get (eliminate n p.natDegree q.natDegree a b)) (remainderStep p q) := by
  constructor
  · exact natDegree_le_iff_coeff_eq_zero.mpr fun _ hi ↦
      step_vanish hq he (ha.bound.trans hi.le)
  intro i hi
  simp only [eliminate,get_save _ hi,step_coeff,map_sub,ha.coeff _ hi]
  split
  · rw [map_mul,map_div₀,ha.coeff _ ha.bound,hb.coeff _ hb.bound,hb.coeff _ (by omega)]
    rfl
  rw [map_zero]

theorem step_smaller (hq : q ≠ 0) (he : q.natDegree ≤ p.natDegree)
    (hz : remainderStep p q ≠ 0) : (remainderStep p q).natDegree < p.natDegree := by
  apply lt_of_not_ge
  intro h
  exact leadingCoeff_ne_zero.mpr hz (step_vanish hq he h)

end FiniteHilbert.Dense
