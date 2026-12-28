import FiniteHilbert.JointMonicDivision
import Mathlib.Algebra.Polynomial.RingDivision

/-! Colliding factors yield their summed order in exactly the same limit. -/
noncomputable section
open HilbertModality Module Polynomial
namespace FiniteHilbert.Segre.Collision

variable {m n : ℕ} {S : Set (Law m × Vec n)} {b : Law m} {u : Vec n}

variable {I : Type} {T : Finset I} {ι : I → Fin n} {t : ℂ}

def divisor (m : ℕ) (T : Finset I) (ι : I → Fin n) (r : I → ℕ) : Polynomial (Coeffs m n) :=
  ∏ i ∈ T, (Polynomial.X - Polynomial.C (MvPolynomial.X (ι i)))^(r i)

theorem divisor_monic (m : ℕ) (T : Finset I) (ι : I → Fin n) (r : I → ℕ) :
    (divisor m T ι r).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow _

theorem divisor_value (b : Law m) (u : Vec n) (T : Finset I) (ι : I → Fin n) (r : I → ℕ) :
    (divisor m T ι r).map (atPoint b u) =
      ∏ i ∈ T, (Polynomial.X - Polynomial.C (u (ι i)))^(r i) := by
  simp [divisor,Polynomial.map_prod,atPoint]

theorem order_sum (h : JointLimit S b u) (r : I → ℕ) (P : Polynomial (Coeffs m n))
    (hu : ∀ i ∈ T, u (ι i) = t) (hi : ∀ a v, (a,v) ∈ S → Set.InjOn (v ∘ ι) T)
    (hp : ∀ a v, (a,v) ∈ S → ∀ i ∈ T,
      (Polynomial.X - Polynomial.C (v (ι i)))^(r i) ∣ P.map (atPoint a v)) :
    (Polynomial.X - Polynomial.C t)^(∑ i ∈ T, r i) ∣ P.map (atPoint b u) := by
  have he : (divisor m T ι r).map (atPoint b u) =
      (Polynomial.X - Polynomial.C t)^(∑ i ∈ T, r i) := by
    rw [divisor_value,← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i h' ↦ by rw [hu i h']
  rw [← he]
  apply joint_dvd h (divisor_monic ..)
  intro a v hv
  rw [divisor_value]
  apply Finset.prod_dvd_of_coprime _ (hp a v hv)
  intro i h₁ j h₂ hn
  have hj : v (ι i) ≠ v (ι j) := fun e ↦ hn (hi a v hv h₁ h₂ e)
  exact (pairwise_coprime_X_sub_C Function.injective_id hj).pow

end FiniteHilbert.Segre.Collision
