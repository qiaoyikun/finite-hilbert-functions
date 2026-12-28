import FiniteHilbert.ShortRepresentative
import FiniteHilbert.WeightedProduct

/-! The same rectangular map realizes all moments through the dimension difference. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Compression

open Collision
variable {K : Type*} [Field K] {p q a b u v : K[X]} {m n r k : ℕ}

theorem compress_moment (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (ha : a.natDegree + q.natDegree ≤ p.natDegree) (x y : AdjoinRoot q) :
    weighted hp q (times p a (embedShort p u hq x)) (embedShort p u hq y) =
      weighted hq (-v) (times q a x) y := by
  by_cases he : q = 1
  · subst q
    simp [short_one x]
  have hx := short_degree hq he x
  have hy := short_degree hq he y
  have hd : (a*short hq x*short hq y).natDegree + 1 < p.natDegree + q.natDegree := by
    have h1 := natDegree_mul_le (p := a) (q := short hq x)
    have h2 := natDegree_mul_le (p := a*short hq x) (q := short hq y)
    omega
  have hres := residue_equal hp hq h hd
  rw [weighted_apply,weighted_apply,times,LinearMap.mulLeft_apply,
    mul_left_comm (AdjoinRoot.mk p q),recover_short h,embedShort_eq,
    times,LinearMap.mulLeft_apply]
  simp only [map_mul (AdjoinRoot.mk p),map_mul (AdjoinRoot.mk q),
    AdjoinRoot.mk_leftInverse hq x,AdjoinRoot.mk_leftInverse hq y,short] at hres ⊢
  convert hres using 2 <;> ring

theorem compress_pair (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (hd : q.natDegree < p.natDegree) (x y : AdjoinRoot q) :
    let E := embedShort p u hq
    weighted hp q (E x) (E y) = weighted hq (-v) x y ∧
    weighted hp q (companionOp p (E x)) (E y) = weighted hq (-v) (companionOp q x) y := by
  refine ⟨?_,compress_moment hp hq h (a := Polynomial.X) (by rw [natDegree_X]; omega) x y⟩
  simpa only [times,map_one,LinearMap.mulLeft_apply,one_mul] using
    compress_moment hp hq h (a := 1) (by rw [natDegree_one]; omega) x y

end FiniteHilbert.Segre.Compression
