import FiniteHilbert.FlowMatrix

/-!
# Derivations increasing the filtration by at least k

A generator assignment in degree at least k+1 increases the
order of any polynomial by at least k.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n k d : ℕ} {D : Derivation ℂ (Poly n) (Poly n)}

theorem field_values (hD : ∀ i, D (X i) ∈ variableIdeal n ^ (k+1)) (p : Poly n) :
    D p ∈ variableIdeal n ^ (k+1) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change D (algebraMap ℂ _ c) ∈ _
    rw [D.map_algebraMap]
    exact Ideal.zero_mem _
  | add p q hp hq =>
    rw [map_add]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hD i)) (Ideal.mul_mem_left _ _ hp)

theorem field_order (hD : ∀ i, D (X i) ∈ variableIdeal n ^ (k+1))
    {p : Poly n} (hp : p ∈ variableIdeal n ^ d) :
    D p ∈ variableIdeal n ^ (d+k) := by
  induction d generalizing p with
  | zero =>
    rw [zero_add]
    exact Ideal.pow_le_pow_right (Nat.le_succ _) (field_values hD p)
  | succ d ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro x hx y hy
      rw [D.leibniz,smul_eq_mul,smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [show d.succ+k = d+(k+1) by omega,pow_add]
        exact Ideal.mul_mem_mul hx (field_values hD y)
      rw [show d.succ+k = 1+(d+k) by omega,pow_add,pow_one]
      exact Ideal.mul_mem_mul hy (ih hx)
    intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy

theorem linear_order (T : Square n) {p : Poly n} (hp : p ∈ variableIdeal n ^ d) :
    fieldMap n T p ∈ variableIdeal n ^ d := by
  apply field_order (k := 0) _ hp
  intro i
  rw [field_X]
  exact homogeneous_mem_variable_power (linearForm_homogeneous _)

/-- Descent through any surjective algebra homomorphism. -/
theorem descend {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (q : R →ₐ[ℂ] S) (hs : Function.Surjective q) (d : Derivation ℂ R R)
    (hd : ∀ p, q p = 0 → q (d p) = 0) :
    ∃ E : Derivation ℂ S S, ∀ p, E (q p) = q (d p) := by
  obtain ⟨σ,hσ⟩ := LinearMap.exists_rightInverse_of_surjective q.toLinearMap
    (LinearMap.range_eq_top.mpr hs)
  let f := q.toLinearMap.comp (d.toLinearMap.comp σ)
  have hf (p : R) : f (q p) = q (d p) := by
    have he : q (σ (q p)) = q p := DFunLike.congr_fun hσ (q p)
    have hp := hd (σ (q p) - p) (by rw [map_sub,he,sub_self])
    rw [map_sub,map_sub,sub_eq_zero] at hp
    exact hp
  have hl (a b) : f (a*b) = a • f b + b • f a := by
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    rw [← map_mul,hf,d.leibniz,hf,hf]
    simp only [smul_eq_mul,map_add,map_mul]
  exact ⟨Derivation.mk' f hl,hf⟩

end FiniteHilbert.Terminal.Flow
