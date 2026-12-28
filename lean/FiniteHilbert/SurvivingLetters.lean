import FiniteHilbert.RankDrops
import FiniteHilbert.OppositeStep

/-!
# Peeling an opposite pair preserves every other letter kernel
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U W : Submodule ℂ V} {a : ℂ}

theorem kernel_survives (h : Stable A U) {b : ℂ} (hb : b ≠ a) :
    nullity (factor (part (h.shifted a)) b) = nullity (factor (part h) b) := by
  rw [shifted_nullity,shifted_nullity]
  suffices he : U.map (factor A a) ⊓ LinearMap.ker (factor A b) =
      U ⊓ LinearMap.ker (factor A b) by rw [he]
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have hf : A x = b • x := sub_eq_zero.mp (by
    rw [← factor_apply]; exact (LinearMap.mem_ker.mp hx.2))
  apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr hb)).mp
  exact ⟨x,hx.1,by rw [factor_apply,hf,sub_smul]⟩

theorem peel (h : Stable A U) (ha : a ≠ 0) :
    ∃ (W : Submodule ℂ V) (hw : Stable A W), W ≤ U ∧
      finrank ℂ W + nullity (factor (part h) a) + nullity (factor (part h) (-a)) =
        finrank ℂ U ∧
      size (part h) false ≤ size (part hw) false +
        nullity (factor (part h) a)*nullity (factor (part h) (-a)) ∧
      nullity (part hw) = nullity (part h) ∧
      ∀ b : ℂ, b ≠ a → b ≠ -a →
        nullity (factor (part hw) b) = nullity (factor (part h) b) := by
  have hk (b : ℂ) (hb : b ≠ a) (hb' : b ≠ -a) :
      nullity (factor (part ((h.shifted a).shifted (-a))) b) =
        nullity (factor (part h) b) :=
    (kernel_survives (h.shifted a) hb').trans (kernel_survives h hb)
  refine ⟨_,(h.shifted a).shifted (-a),((h.shifted a).shift (-a)).trans (h.shift a),
    ?_,(h.double a).pair_bound ha false,?_,hk⟩
  · have := shifted_rank h a
    have := paired_rank h ha
    omega
  simpa only [factor,zero_smul,sub_zero] using hk 0 (Ne.symm ha)
    (Ne.symm (neg_ne_zero.mpr ha))

end FiniteHilbert.Terminal.Quadrics
