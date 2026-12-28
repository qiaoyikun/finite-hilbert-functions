import FiniteHilbert.RootQuotient

/-! The top coefficient of a reduced product detects every nonzero class. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}

def residue (hp : p.Monic) : AdjoinRoot p →ₗ[K] K :=
  (Polynomial.lcoeff K (p.natDegree-1)).comp (AdjoinRoot.modByMonicHom hp)

theorem residue_mk (hp : p.Monic) (a : K[X]) :
    residue hp (AdjoinRoot.mk p a) = (a %ₘ p).coeff (p.natDegree-1) := by
  rw [residue,LinearMap.comp_apply,Polynomial.lcoeff_apply,AdjoinRoot.modByMonicHom_mk]

theorem residue_detects (hp : p.Monic) {x : AdjoinRoot p} (hx : x ≠ 0) :
    ∃ k, residue hp (x * AdjoinRoot.mk p (Polynomial.X^k)) ≠ 0 := by
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  let r := a %ₘ p
  have he : AdjoinRoot.mk p r = AdjoinRoot.mk p a :=
    by simpa only [r,AdjoinRoot.modByMonicHom_mk] using
      AdjoinRoot.mk_leftInverse hp (AdjoinRoot.mk p a)
  have hn : r ≠ 0 := by
    intro h
    exact hx (by rw [← he,h,map_zero])
  have hd : r.natDegree < p.natDegree :=
    natDegree_lt_natDegree hn (degree_modByMonic_lt a hp)
  let k := p.natDegree - 1 - r.natDegree
  have hk : r.natDegree + k = p.natDegree-1 := by unfold k; omega
  have ht : (r * Polynomial.X^k).degree < p.degree := by
    apply degree_lt_degree
    rw [natDegree_mul_X_pow k hn,hk]
    omega
  refine ⟨k,?_⟩
  rw [← he,← map_mul,residue_mk,(modByMonic_eq_self_iff hp).mpr ht,← hk,coeff_mul_X_pow]
  exact leadingCoeff_ne_zero.mpr hn

end FiniteHilbert.Segre.Collision
