import FiniteHilbert.RootMatchTest
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Basic

/-! Taking a limit of ordered root tuples in a fixed affine chart. -/
noncomputable section
open HilbertModality Filter
namespace FiniteHilbert.BinaryForms

open scoped Classical Topology
variable {n : ℕ} {u v : Vec n} {a b c : ℂ}

theorem tuple_limit {S : Set (Vec n)} (F : ℂ → Vec n) (hc : ContinuousAt F 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t ∈ S) : Limit S (F 0) := by
  intro p hp
  by_contra hn
  have he := ((MvPolynomial.continuous_eval p).continuousAt.comp hc).eventually_ne hn
  obtain ⟨t,ht,h⟩ := (hf.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact h (hp _ ht)

theorem constant_limit (u : Vec n) (c : ℂ) : Limit (images u) (fun _ ↦ c) := by
  let F : ℂ → Vec n := fun t i ↦ c + t * u i
  have he : F 0 = fun _ ↦ c := by funext i; simp [F]
  rw [← he]
  apply tuple_limit F
  · exact continuousAt_pi.mpr fun i ↦ continuousAt_const.add
      (continuousAt_id.mul continuousAt_const)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (descent (RingHom.id ℂ) u (F t)).mpr
    (Mobius.affine c t ht (fun _ ↦ rfl))

end FiniteHilbert.BinaryForms
