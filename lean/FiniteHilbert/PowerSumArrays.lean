import FiniteHilbert.PowerSumIdentity
import FiniteHilbert.DenseEliminate

/-! Compute the power sums or the product coefficients in quadratic time. -/
open Polynomial FiniteHilbert.Dense
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d n k i : ℕ}
variable {φ : K →+* L} {u : Fin d → L} {a b : ℕ → K}

def tabulate (x : K) (f : ℕ → (ℕ → K) → K) : ℕ → Array K
  | 0 => #[x]
  | k+1 =>
    let p := tabulate x f k
    p.push (f k (get p))

theorem tabulate_size (x : K) (f : ℕ → (ℕ → K) → K) (n : ℕ) :
    (tabulate x f n).size = n+1 := by
  induction n <;> simp_all [tabulate]

theorem tabulate_spec {x : K} {f : ℕ → (ℕ → K) → K} {v : ℕ → L}
    (hx : φ x = v 0)
    (hs : ∀ j < n, ∀ b : ℕ → K, (∀ i ≤ j, φ (b i) = v i) → φ (f j b) = v (j+1))
    (hi : i ≤ n) : φ (get (tabulate x f n) i) = v i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact hx
  | succ k ih =>
    have he {r} (hr : r ≤ k) := ih (fun j hj ↦ hs j (by omega)) hr
    rw [tabulate,Dense.get,Array.getElem?_push,tabulate_size]
    split
    · subst i
      exact hs k (by omega) _ (fun r hr ↦ he hr)
    exact he (by omega)

def sums (d : ℕ) (c : ℕ → K) (n : ℕ) : Array K :=
  tabulate (d : K) (fun j s ↦
    -((j:K)+1) * c (j+1) - ∑ i ∈ Finset.range j, c (i+1) * s (j-i)) n

def coefficients (s : ℕ → K) (n : ℕ) : Array K :=
  tabulate 1 (fun j c ↦
    -(s (j+1) + ∑ i ∈ Finset.range j, c (i+1) * s (j-i)) / ((j:K)+1)) n



theorem sums_spec (h : ∀ j ≤ n, φ (a j) = (characteristic u).coeff j)
    (hi : i ≤ n) : φ (get (sums d a n) i) = powerSum u i := by
  refine tabulate_spec (by rw [map_natCast,power_zero]) ?_ hi
  intro j hj b hb
  simp only [map_sub,map_mul,map_add,map_neg,map_natCast,map_one,map_sum]
  rw [h (j+1) hj,sub_eq_iff_eq_add,← newton u j]
  congr 1
  refine Finset.sum_congr rfl fun i hin ↦ ?_
  have := Finset.mem_range.mp hin
  rw [h _ (by omega),hb _ (by omega)]

theorem coefficients_spec [CharZero L] (h : ∀ j ≤ n, φ (a j) = powerSum u j)
    (hi : i ≤ n) : φ (get (coefficients a n) i) = (characteristic u).coeff i := by
  refine tabulate_spec (v := (characteristic u).coeff) (by rw [map_one,constant_coeff]) ?_ hi
  intro j hj b hb
  simp only [map_div₀,map_mul,map_add,map_neg,map_natCast,map_one,map_sum]
  have hn : (j : L) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [div_eq_iff hn,h (j+1) hj,neg_eq_iff_eq_neg,mul_comm,← neg_mul,← newton u j]
  congr 1
  refine Finset.sum_congr rfl fun i hin ↦ ?_
  have := Finset.mem_range.mp hin
  rw [hb _ (by omega),h _ (by omega)]

end FiniteHilbert.Moments
