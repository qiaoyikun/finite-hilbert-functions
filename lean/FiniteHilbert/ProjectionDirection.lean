import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# An integral direction with nonvanishing leading coefficient

For a nonzero complex polynomial in finitely many variables, choose
a positive integer vector away from the top homogeneous part's zero
locus. Every parallel translate sees the same nonzero leading term.
-/

noncomputable section
open MvPolynomial
namespace FiniteHilbert.Projection

variable {ι : Type} {p : MvPolynomial ι ℂ}

theorem positive_grid [Finite ι] (hp : p ≠ 0) :
    ∃ v : ι → ℕ, (∀ i, 0 < v i) ∧ eval (fun i ↦ (v i : ℂ)) p ≠ 0 := by
  classical
  let S (i : ι) := (Finset.range (degreeOf i p + 1)).image (fun n : ℕ ↦ ((n+1 : ℕ) : ℂ))
  have hi : Function.Injective (fun n : ℕ ↦ ((n+1 : ℕ) : ℂ)) :=
    fun _ _ he ↦ Nat.succ.inj (Nat.cast_injective (R := ℂ) he)
  by_contra! hn
  apply hp
  apply eq_zero_of_eval_zero_at_prod_finset p S
  · intro i
    unfold S
    rw [Finset.card_image_of_injective _ hi,Finset.card_range]
    omega
  intro x hx
  choose a _ ha using fun i ↦ Finset.mem_image.mp (hx i)
  rw [← show (fun i ↦ ((a i+1 : ℕ) : ℂ)) = x from funext ha]
  exact hn _ (fun i ↦ Nat.succ_pos (a i))

theorem top_part_ne_zero (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨d,hd,he⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun v ↦ v.degree)
  change p.totalDegree = d.degree at he
  intro h
  have h0 := congrArg (coeff d) h
  rw [coeff_homogeneousComponent,if_pos he.symm,coeff_zero] at h0
  exact mem_support_iff.mp hd h0

def onLine (v x : ι → ℂ) : MvPolynomial ι ℂ →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (v i) * Polynomial.X + Polynomial.C (x i))

theorem onLine_eval (v x : ι → ℂ) (t : ℂ) (p : MvPolynomial ι ℂ) :
    Polynomial.eval t (onLine v x p) = eval (fun i ↦ v i * t + x i) p := by
  rw [p.as_sum,map_sum,Polynomial.eval_finset_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [onLine,eval₂Hom_monomial,eval_monomial,Finsupp.prod,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X]


theorem onLine_coeff (p : MvPolynomial ι ℂ) {v : ι → ℂ}
    (hv : ∀ i, v i ≠ 0) (x : ι → ℂ) :
    (onLine v x p).coeff p.totalDegree = eval v (homogeneousComponent p.totalDegree p) := by
  classical
  let L (i : ι) := Polynomial.C (v i) * Polynomial.X + Polynomial.C (x i)
  have hc (i) : (L i).leadingCoeff = v i := Polynomial.leadingCoeff_linear (hv i)
  have hn (i) : L i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp ((hc i).symm ▸ hv i)
  have hdeg (i) : (L i).natDegree = 1 := Polynomial.natDegree_linear (hv i)
  have he (d : ι →₀ ℕ) : (∏ i ∈ d.support, L i ^ d i).natDegree = d.degree := by
    rw [Polynomial.natDegree_prod _ _ (fun i _ ↦ pow_ne_zero _ (hn i))]
    simp only [Polynomial.natDegree_pow,hdeg,mul_one]
    rfl
  rw [homogeneousComponent_apply,map_sum,Finset.sum_filter]
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro d hd
  rw [onLine,eval₂Hom_monomial,Polynomial.coeff_C_mul,Finsupp.prod]
  change coeff d p * (∏ i ∈ d.support, L i ^ d i).coeff _ = _
  split
  · rename_i h
    rw [← h,← he d,Polynomial.coeff_natDegree,Polynomial.leadingCoeff_prod,eval_monomial]
    simp only [Polynomial.leadingCoeff_pow,hc,Finsupp.prod]
  rename_i h
  have hlt : d.degree < p.totalDegree := lt_of_le_of_ne (le_totalDegree hd) h
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((he d).trans_lt hlt),mul_zero]


/-- Every translate of the chosen line meets the hypersurface in a finite set. -/
theorem finite_direction [Finite ι] (hp : p ≠ 0) :
    ∃ v : ι → ℚ, (∀ i, v i ≠ 0) ∧
      ∀ x : ι → ℂ, {t : ℂ | eval (fun i ↦ (v i : ℂ) * t + x i) p = 0}.Finite := by
  obtain ⟨v,hv,hn⟩ := positive_grid (top_part_ne_zero hp)
  refine ⟨fun i ↦ v i,fun i ↦ Nat.cast_ne_zero.mpr (hv i).ne',?_⟩
  intro x
  have hv' (i) : (v i : ℂ) ≠ 0 := by exact_mod_cast (hv i).ne'
  have hne : onLine (fun i ↦ (v i : ℂ)) x p ≠ 0 := by
    intro h
    apply hn
    rw [← onLine_coeff p hv' x,h,Polynomial.coeff_zero]
  refine (Polynomial.finite_setOf_isRoot hne).subset ?_
  intro t ht
  change Polynomial.eval t (onLine (fun i ↦ (v i : ℂ)) x p) = 0
  rw [onLine_eval]
  simpa only [Rat.cast_natCast] using ht

end FiniteHilbert.Projection
