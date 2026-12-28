import FiniteHilbert.RootQuotientRank

/-! A direct calculation with a coprime complementary factor. -/
noncomputable section
open Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

variable {K : Type*} [Field K] {p d g : K[X]}

theorem factor_bezout {b q : K[X]} (hq : IsCoprime q b) (m j : ℕ) :
    ∃ u v, u*(b^m*q) + v*b^j = b^(min j m) := by
  rcases le_total j m with h | h
  · exact ⟨0,1,by simp [min_eq_left h]⟩
  obtain ⟨a,c,hac⟩ := hq.pow_right (n := j-m)
  refine ⟨a,c,?_⟩
  rw [min_eq_right h]
  calc
    _ = (a*q + c*b^(j-m))*b^m := by
      rw [add_mul,mul_assoc c,← pow_add,Nat.sub_add_cancel h]
      ring
    _ = _ := by rw [hac,one_mul]

theorem factor_nullity {b q : K[X]} {m : ℕ} (hp : p.Monic) (hb : b.Monic)
    (he : p = b^m*q) (hq : IsCoprime q b) (j : ℕ) :
    finrank K (LinearMap.ker (times p (b^j))) = b.natDegree * min j m := by
  subst p
  rw [times_nullity hp (hb.pow (min j m))
    (dvd_mul_of_dvd_left (pow_dvd_pow b (min_le_right j m)) q)
    (pow_dvd_pow b (min_le_left j m)) (factor_bezout hq m j),natDegree_pow,mul_comm]

end FiniteHilbert.Segre.Collision
