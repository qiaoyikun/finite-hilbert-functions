import FiniteHilbert.BezoutResidues

/-! Linear lifting of short representatives between two different polynomial quotients. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Compression

open Collision
variable {K : Type*} [Field K] {p q a b u v : K[X]} {m n r k : ℕ}

def classOf (p : K[X]) : K[X] →ₗ[K] AdjoinRoot p :=
  (Polynomial.aeval (AdjoinRoot.root p)).toLinearMap

theorem classOf_apply (p a : K[X]) : classOf p a = AdjoinRoot.mk p a :=
  AdjoinRoot.aeval_eq a

abbrev short (hq : q.Monic) := AdjoinRoot.modByMonicHom hq

theorem short_degree (hq : q.Monic) (h : q ≠ 1) (x : AdjoinRoot q) :
    (short hq x).natDegree < q.natDegree := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [short,AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt a hq h

theorem short_one (x : AdjoinRoot (1 : K[X])) : x = 0 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  exact AdjoinRoot.mk_eq_zero.mpr (one_dvd a)

def embedShort (p u : K[X]) (hq : q.Monic) : AdjoinRoot q →ₗ[K] AdjoinRoot p :=
  (times p u).comp ((classOf p).comp (short hq))

theorem embedShort_eq (p u : K[X]) (hq : q.Monic) (x : AdjoinRoot q) :
    embedShort p u hq x = AdjoinRoot.mk p (u*short hq x) := by
  rw [embedShort,LinearMap.comp_apply,LinearMap.comp_apply,classOf_apply,times_mk]

theorem recover_short (h : u*q+v*p = 1) (hq : q.Monic) (x : AdjoinRoot q) :
    AdjoinRoot.mk p q * embedShort p u hq x = AdjoinRoot.mk p (short hq x) := by
  rw [embedShort_eq,map_mul,← mul_assoc,mul_comm _ (AdjoinRoot.mk p u),
    unit_of_bezout h,one_mul]

end FiniteHilbert.Segre.Compression
