import FiniteHilbert.RootPairing

/-! Multiplication by the extra monic factor preserves the top reduced coefficient. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Compression

open Collision
variable {K : Type*} [Field K] {p q a b u v : K[X]} {m n r k : ℕ}

theorem residue_small (hp : p.Monic) (ha : a.natDegree + 1 < p.natDegree) :
    residue hp (AdjoinRoot.mk p a) = 0 := by
  rw [residue_mk,(modByMonic_eq_self_iff hp).mpr (degree_lt_degree (by omega))]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem residue_multiple (hp : p.Monic) (hq : q.Monic) (a : K[X]) :
    residue (hp.mul hq) (AdjoinRoot.mk (p*q) (a*q)) = residue hp (AdjoinRoot.mk p a) := by
  by_cases he : p = 1
  · subst p
    rw [AdjoinRoot.mk_eq_zero.mpr (show 1*q ∣ a*q by simp),
      AdjoinRoot.mk_eq_zero.mpr (one_dvd a),map_zero,map_zero]
  have hd := natDegree_modByMonic_lt a hp he
  have hu : (p*q).natDegree = p.natDegree+q.natDegree := natDegree_mul hp.ne_zero hq.ne_zero
  have eq : AdjoinRoot.mk (p*q) (a*q) = AdjoinRoot.mk (p*q) ((a %ₘ p)*q) := by
    rw [AdjoinRoot.mk_eq_mk,modByMonic_eq_sub_mul_div _ hp]
    exact ⟨a /ₘ p,by ring⟩
  rw [eq,residue_mk,residue_mk,(modByMonic_eq_self_iff (hp.mul hq)).mpr
    (degree_lt_degree (natDegree_mul_le.trans_lt (by omega))),
    show (p*q).natDegree-1 = p.natDegree-1+q.natDegree by omega,
    coeff_mul_of_natDegree_le (show (a %ₘ p).natDegree ≤ p.natDegree-1 by omega) le_rfl,
    hq.coeff_natDegree,mul_one]

end FiniteHilbert.Segre.Compression
