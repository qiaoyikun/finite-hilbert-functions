import FiniteHilbert.ProductResidue

/-! Bézout gives two nondegenerate residue functionals with the same low moments. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Compression

open Collision
variable {K : Type*} [Field K] {p q a b u v : K[X]} {m n r k : ℕ}

theorem residue_split (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1) (a : K[X]) :
    residue hp (AdjoinRoot.mk p (u*a)) + residue hq (AdjoinRoot.mk q (v*a)) =
      residue (hp.mul hq) (AdjoinRoot.mk (p*q) a) := by
  have ht : residue hq (AdjoinRoot.mk q (v*a)) =
      residue (hp.mul hq) (AdjoinRoot.mk (p*q) (v*a*p)) := by
    rw [← residue_multiple hq hp,residue_mk,residue_mk,mul_comm q p]
  rw [ht,← residue_multiple hp hq,← map_add,← map_add,
    show u*a*q+v*a*p = a by linear_combination a*h]

theorem residue_equal (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (ha : a.natDegree + 1 < p.natDegree + q.natDegree) :
    residue hp (AdjoinRoot.mk p (u*a)) = residue hq (AdjoinRoot.mk q (-v*a)) := by
  rw [neg_mul,map_neg,map_neg,← eq_neg_iff_add_eq_zero.symm,residue_split hp hq h]
  exact residue_small _ (by rwa [natDegree_mul hp.ne_zero hq.ne_zero])

theorem unit_of_bezout (h : u*q+v*p = 1) : AdjoinRoot.mk p u * AdjoinRoot.mk p q = 1 := by
  have ht := congrArg (AdjoinRoot.mk p) h
  rw [map_add,map_mul,map_mul,AdjoinRoot.mk_eq_zero.mpr (dvd_refl p),mul_zero,add_zero,
    map_one] at ht
  exact ht

theorem weights_unit (h : u*q+v*p = 1) :
    IsUnit (AdjoinRoot.mk p u) ∧ IsUnit (AdjoinRoot.mk q (-v)) := by
  rw [map_neg]
  exact ⟨isUnit_of_mul_eq_one _ _ (unit_of_bezout h),
    (isUnit_of_mul_eq_one _ _ (unit_of_bezout ((add_comm ..).trans h))).neg⟩

end FiniteHilbert.Segre.Compression
