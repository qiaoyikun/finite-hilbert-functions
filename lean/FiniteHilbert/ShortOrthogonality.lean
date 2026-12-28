import FiniteHilbert.CyclicCompression

/-! Low degree gives both cancellations required by the Laurent family. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}

theorem short_isotropic (hp : p.Monic) (hd : p.natDegree = q.natDegree + 2*k + 1)
    (ha : a.natDegree < k) (hb : b.natDegree < k) :
    productPair hp q (AdjoinRoot.mk p a) (AdjoinRoot.mk p b) = 0 := by
  have h (c : ℂ[X]) (hc : c.natDegree ≤ k) :
      weighted hp q (AdjoinRoot.mk p c) (AdjoinRoot.mk p b) = 0 := by
    rw [weighted_mk]
    apply residue_small
    have := natDegree_mul_le (p := q) (q := c)
    have := natDegree_mul_le (p := q*c) (q := b)
    omega
  rw [pair_eq,companionOp,times_mk,h a ha.le,
    h (Polynomial.X*a) (natDegree_mul_le.trans (by rw [natDegree_X]; omega))]
  funext i
  fin_cases i <;> rfl

theorem short_orthogonal (hp : p.Monic) (hq : q.Monic) (h : u*q+v*p = 1)
    (hd : p.natDegree = q.natDegree + 2*k + 1) (ha : a.natDegree < k) (x : AdjoinRoot q) :
    productPair hp q (AdjoinRoot.mk p a) (embedShort p u hq x) = 0 := by
  by_cases he : q = 1
  · subst q
    rw [short_one x,map_zero,map_zero]
  have hz (c : ℂ[X]) (hc : c.natDegree ≤ k) :
      weighted hp q (AdjoinRoot.mk p c) (embedShort p u hq x) = 0 := by
    rw [weighted_apply,mul_comm (AdjoinRoot.mk p q),mul_assoc,recover_short h,← map_mul]
    exact residue_small hp (by
      have := natDegree_mul_le (p := c) (q := short hq x)
      have := short_degree hq he x
      omega)
  rw [pair_eq,companionOp,times_mk,hz a ha.le,
    hz (Polynomial.X*a) (natDegree_mul_le.trans (by rw [natDegree_X]; omega))]
  funext i
  fin_cases i <;> rfl

end FiniteHilbert.Segre.Compression
