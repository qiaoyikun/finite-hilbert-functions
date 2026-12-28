import FiniteHilbert.CrossTests
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Complex.Basic

/-! Rational approximation preserving the inequalities between
cross ratios of a finite configuration. -/
noncomputable section
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Topology Classical
open Filter
variable {ι κ : Type}

theorem approx_rat {S : Set (ι → ℝ)} {a : ι → ℝ} (hS : S ∈ 𝓝 a) :
    ∃ b : ι → ℚ, (fun i ↦ (b i : ℝ)) ∈ S := by
  have hd : DenseRange (fun b : ι → ℚ ↦ fun i ↦ (b i : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  obtain ⟨_,hs,b,rfl⟩ := mem_closure_iff_nhds.mp (hd a) S hS
  exact ⟨b,hs⟩

theorem cross_near [Fintype κ] {f : (ι → ℝ) → κ → ℂ} {a : ι → ℝ}
    (hc : ContinuousAt f a) (hi : Function.Injective (f a)) (hn : ∀ i, f a i ≠ 0) :
    ∀ᶠ b in 𝓝 a, let y := f b
      Function.Injective y ∧ ReflectsCross (f a) y ∧ ∀ i, y i ≠ 0 := by
  obtain ⟨p,hp,h⟩ := cross_open hi
  have h₁ := ((MvPolynomial.continuous_eval p).continuousAt.comp hc).eventually_ne hp
  have h₂ : ∀ᶠ x in 𝓝 a, ∀ i, f x i ≠ 0 :=
    eventually_all.mpr fun i ↦ (continuousAt_pi.mp hc i).eventually_ne (hn i)
  exact (h₁.and h₂).mono fun b hh ↦ ⟨(h _ hh.1).1,(h _ hh.1).2,hh.2⟩

end FiniteHilbert.BinaryForms.Ordered
