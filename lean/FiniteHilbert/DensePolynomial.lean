import FiniteHilbert.DenseReading

/-! A coefficient vector gives a unique polynomial of bounded degree. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K L : Type*} [Field K] [Field L] {n i j m r : ℕ}
variable {a b : ℕ → K} {p q : ℂ[X]} {φ : K →+* ℂ}


noncomputable def expand (φ : K →+* ℂ) (n : ℕ) (a : ℕ → K) : ℂ[X] :=
  ∑ i ∈ Finset.range (n+1), C (φ (a i)) * X^i

theorem expand_coeff (φ : K →+* ℂ) (n : ℕ) (a : ℕ → K) (i : ℕ) :
    (expand φ n a).coeff i = if i ≤ n then φ (a i) else 0 := by
  simp only [expand,finset_sum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,
    Finset.mem_range,Nat.lt_succ_iff]

theorem reads_expand (φ : K →+* ℂ) (n : ℕ) (a : ℕ → K) :
    Reads φ n a (expand φ n a) := by
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [expand_coeff,if_neg (not_le.mpr hi)]
  intro i hi
  rw [expand_coeff,if_pos hi]

theorem Reads.eq (h : Reads φ n a p) : expand φ n a = p := by
  ext i
  rw [expand_coeff]
  split
  · exact h.coeff _ ‹_›
  exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.bound (lt_of_not_ge ‹_›))).symm

theorem Reads.shrink (h : Reads φ n a p) (hm : m ≤ n) (hp : p.natDegree ≤ m) :
    Reads φ m a p := ⟨hp,fun i hi ↦ h.coeff i (hi.trans hm)⟩

theorem expand_inj (φ : K →+* ℂ) :
    expand φ n a = expand φ n b ↔ ∀ i, i ≤ n → a i = b i := by
  constructor
  · intro h i hi
    apply φ.injective
    rw [(reads_expand φ n a).coeff _ hi,h,(reads_expand φ n b).coeff _ hi]
  intro h
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

end FiniteHilbert.Dense
