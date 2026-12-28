import FiniteHilbert.DescendingProduct
import FiniteHilbert.DensePolynomial
import FiniteHilbert.DenseReading

/-! Exact monic quotient in a fixed-size coefficient buffer. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]} {E : Finset ℂ}

variable [DecidableEq K]

def quotient (d : ℕ) (a b : ℕ → K) : Array K :=
  let n := last d a
  let m := last d b
  let r := n-m
  let v := divide r (descending n a) (descending m b)
  save d (descending r (get v))

theorem Reads.quotient (ha : Reads φ d a p) (hb : Reads φ d b g)
    (hg : g ≠ 0) (hq : q.Monic) (he : q * g = C g.leadingCoeff * p) :
    Reads φ d (get (Dense.quotient d a b)) q := by
  have hl := leadingCoeff_ne_zero.mpr hg
  have hs : q.natDegree + g.natDegree = p.natDegree := by
    rw [← natDegree_mul hq.ne_zero hg,he,natDegree_C_mul hl]
  have hr : p.natDegree - g.natDegree = q.natDegree := by omega
  have hq' : q.natDegree ≤ d := by have := ha.bound; omega
  have hm : reflect q.natDegree q * reflect g.natDegree g =
      C ((reflect g.natDegree g).coeff 0) * reflect p.natDegree p := by
    rw [← reflect_mul _ _ le_rfl le_rfl,hs,he,reflect_C_mul,reflect_constant]
  simp only [Dense.quotient,ha.last_eq,hb.last_eq,hr]
  apply Reads.save
  refine ⟨hq',fun i _ ↦ ?_⟩
  by_cases hi : i ≤ q.natDegree
  · rw [Dense.descending,if_pos hi]
    rw [divide_spec (fun l _ ↦ (ha.shrink ha.bound le_rfl).descending l)
      (fun l _ ↦ (hb.shrink hb.bound le_rfl).descending l) hm
      (by rw [reflect_constant]; exact hl) (Nat.sub_le _ _)]
    rw [coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self hi]
  rw [Dense.descending,if_neg hi,map_zero,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]

def monic (d : ℕ) (b : ℕ → K) :=
  let c := b (last d b)
  save d fun i ↦ b i / c

theorem Reads.monic (hb : Reads φ d b g) (hg : g ≠ 0)
    (he : g = C g.leadingCoeff * q) :
    Reads φ d (get (Dense.monic d b)) q := by
  have h := leadingCoeff_ne_zero.mpr hg
  have hd := hb.bound
  conv at hd => lhs; arg 1; rw [he]
  rw [natDegree_C_mul h] at hd
  apply Reads.save
  refine ⟨hd,fun i hi ↦ ?_⟩
  rw [map_div₀,hb.lead,hb.coeff _ hi]
  conv => lhs; lhs; arg 1; rw [he]
  rw [coeff_C_mul,mul_div_cancel_left₀ _ h]

end FiniteHilbert.Dense
