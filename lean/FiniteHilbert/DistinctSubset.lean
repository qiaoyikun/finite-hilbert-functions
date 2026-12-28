import FiniteHilbert.DistinctProduct

/-! A gcd cuts out precisely the roots where the second polynomial vanishes. -/
open Polynomial
namespace FiniteHilbert.Dense

variable {K : Type*} [Field K] {φ : K →+* ℂ} {n d j k r : ℕ}
variable {a b : ℕ → K} {p g q : ℂ[X]} {E : Finset ℂ}

open scoped Classical

noncomputable def keep (E : Finset ℂ) (q : ℂ[X]) := E.filter fun z ↦ q.eval z = 0
noncomputable def remove (E : Finset ℂ) (q : ℂ[X]) := E.filter fun z ↦ q.eval z ≠ 0

theorem subset_product (E : Finset ℂ) (q : ℂ[X]) :
    distinctProduct (remove E q) * distinctProduct (keep E q) = distinctProduct E := by
  rw [mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not E (fun z ↦ q.eval z = 0) _

theorem Common.roots_keep (h : Common (distinctProduct E) q g) :
    g.roots = (keep E q).val := by
  have hd := (h g).mp (dvd_refl _)
  have hs := nodup_roots ((distinctProduct_separable E).of_dvd hd.1)
  apply (hs.ext (keep E q).nodup).mpr
  intro z
  rw [mem_roots (h.nonzero (distinctProduct_monic _).ne_zero),← dvd_iff_isRoot,
    h,dvd_iff_isRoot,dvd_iff_isRoot,IsRoot.def,distinctProduct_zero,Finset.mem_val,
    keep,Finset.mem_filter]
  rfl

theorem Common.gcd_keep (h : Common (distinctProduct E) q g) :
    g = C g.leadingCoeff * distinctProduct (keep E q) := by
  have he := eq_prod_roots_of_splits_id (IsAlgClosed.splits g)
  rw [h.roots_keep] at he
  exact he

theorem Common.complement (h : Common (distinctProduct E) q g) :
    distinctProduct (remove E q) * g = C g.leadingCoeff * distinctProduct E := by
  conv => lhs; rhs; rw [h.gcd_keep]
  rw [mul_left_comm,subset_product]

end FiniteHilbert.Dense
