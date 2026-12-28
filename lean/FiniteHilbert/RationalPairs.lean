import FiniteHilbert.RationalApproximation
import FiniteHilbert.ConjugatePairs

/-! Nearby rational parameters preserve the required incidence
inequalities for both pairings at once. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex

def realPairs (a : ι × Bool → ℝ) : ι × Bool → ℂ := paired (ofReal ∘ a)

theorem continuous_pairs {a : ι × Bool → ℝ} (h : ∀ i, realPairs a i ≠ 0) :
    ContinuousAt realPairs a := by
  have hc (j : ι × Bool) :
      ContinuousAt (fun b : ι × Bool → ℝ ↦ (b j : ℂ)) a :=
    (continuous_ofReal.comp (continuous_apply j)).continuousAt
  apply continuousAt_pi.mpr
  rintro ⟨i,_|_⟩
  · exact (hc (i,false)).add ((hc (i,true)).mul continuousAt_const)
  have hn : (a (i,false) : ℂ) - (a (i,true) : ℂ)*I ≠ 0 := by
    intro hz
    apply h (i,true)
    simp only [realPairs,paired,Function.comp_apply,hz,div_zero]
  exact continuousAt_const.div ((hc (i,false)).sub ((hc (i,true)).mul continuousAt_const)) hn

theorem rational_pairs [Fintype ι] {a : ι × Bool → ℂ}
    (hr : Set.range a ⊆ (realBase : Set ℂ)) (hi : AlgebraicIndependent k a) :
    ∃ b : ι × Bool → ℚ, let c := fun i ↦ (b i : ℂ)
      Function.Injective (paired c) ∧ ReflectsCross (paired a) (paired c) ∧
      (∀ p l, paired c (p,!l) * conjugation (paired c (p,l)) = -1) ∧
      Function.Injective (linearPairs c) ∧ ReflectsCross (linearPairs a) (linearPairs c) ∧
      ∀ p l, linearPairs c (p,!l) = conjugation (linearPairs c (p,l)) := by
  have hr' (i) : ∃ r : ℝ, (r : ℂ) = a i := hr (Set.mem_range_self i)
  choose r he using hr'
  have he' : realPairs r = paired a := congrArg paired (funext he)
  have hn : ∀ i, realPairs r i ≠ 0 := by rw [he']; exact (paired_independent hi).ne_zero
  let g (w : ι × Bool → ℝ) := linearPairs (ofReal ∘ w)
  have hg : g r = linearPairs a := congrArg linearPairs (funext he)
  have h₁ := cross_near (continuous_pairs hn)
    (by rw [he']; exact (paired_independent hi).injective) hn
  have h₂ := cross_near (show ContinuousAt g r from linear_continuous.continuousAt)
    (by rw [hg]; exact (linear_independent hi).injective)
    (by rw [hg]; exact (linear_independent hi).ne_zero)
  obtain ⟨b,hb⟩ := approx_rat (h₁.and h₂)
  have hb' : realPairs (fun i ↦ (b i : ℝ)) = paired (fun i ↦ (b i : ℂ)) := by
    unfold realPairs
    exact congrArg paired (funext fun i ↦ by simp)
  have hb'' : g (fun i ↦ (b i : ℝ)) = linearPairs (fun i ↦ (b i : ℂ)) :=
    congrArg linearPairs (funext fun i ↦ by simp)
  have hrb : Set.range (fun i ↦ (b i : ℂ)) ⊆ (realBase : Set ℂ) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨(b i : ℝ),by simp⟩
  simp only [Set.mem_setOf_eq] at hb
  rw [he',hb',hg,hb''] at hb
  exact ⟨b,hb.1.1,hb.1.2.1,paired_conjugation hrb hb.1.2.2,
    hb.2.1,hb.2.2.1,linear_conjugation hrb⟩

end FiniteHilbert.BinaryForms.Ordered
