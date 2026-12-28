import FiniteHilbert.RootQuotient

/-! A rank formula for any principal multiplication operator on a polynomial quotient. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}

def times (p g : K[X]) : End K (AdjoinRoot p) :=
  LinearMap.mulLeft K (AdjoinRoot.mk p g)

theorem times_mk (p g a : K[X]) :
    times p g (AdjoinRoot.mk p a) = AdjoinRoot.mk p (g * a) :=
  (map_mul (AdjoinRoot.mk p) g a).symm

theorem times_range (hp : d ∣ p) (hg : d ∣ g) (hb : ∃ u v, u*p + v*g = d) :
    LinearMap.range (times p g) = LinearMap.ker (reduce hp) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective y
    rw [times_mk,reduce_zero]
    exact dvd_mul_of_dvd_left hg a
  obtain ⟨a,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [reduce_zero]
  rintro ⟨b,rfl⟩
  obtain ⟨u,v,he⟩ := hb
  refine ⟨AdjoinRoot.mk p (v*b),?_⟩
  rw [times_mk,AdjoinRoot.mk_eq_mk]
  exact ⟨-u*b,by rw [← he]; ring⟩

theorem times_nullity (hp : p.Monic) (hd : d.Monic) (h : d ∣ p) (hg : d ∣ g)
    (hb : ∃ u v, u*p + v*g = d) :
    finrank K (LinearMap.ker (times p g)) = d.natDegree := by
  letI := hp.finite_adjoinRoot
  letI := hd.finite_adjoinRoot
  have ht := (times p g).finrank_range_add_finrank_ker
  have hr := (reduce h).finrank_range_add_finrank_ker
  have hdim : finrank K (AdjoinRoot d) = d.natDegree :=
    (AdjoinRoot.powerBasis' hd).finrank
  rw [times_range h hg hb] at ht
  rw [LinearMap.range_eq_top.mpr (reduce_onto h),finrank_top,hdim] at hr
  omega

end FiniteHilbert.Segre.Collision
