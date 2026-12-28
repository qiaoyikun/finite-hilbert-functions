import FiniteHilbert.RankDrops

/-!
# A shifted image retains all eigenspaces except the one being removed
-/
noncomputable section
open Module
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

theorem nullity_retained (h : Stable A U) (he : b ≠ a) :
    nullity (factor (part (h.shifted a)) b) = nullity (factor (part h) b) := by
  rw [shifted_nullity,shifted_nullity]
  apply congrArg (fun W : Submodule ℂ V ↦ finrank ℂ W)
  refine le_antisymm (inf_le_inf_right _ (h.shift a)) (le_inf ?_ inf_le_right)
  intro x hx
  have hb : A x = b • x := by
    have := LinearMap.mem_ker.mp hx.2
    rwa [factor_apply,sub_eq_zero] at this
  apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr he)).mp
  exact ⟨x,hx.1,by rw [factor_apply,hb,sub_smul]⟩

theorem self_retained (h : Stable A U) (he : b ≠ 0) :
    nullity (factor (part h.image) b) = nullity (factor (part h) b) := by
  have := nullity_retained h he
  rw [shifted_nullity,show factor A 0 = A by simp [factor]] at this
  exact (shifted_nullity _ _).trans this

def spectrumAt (A : Module.End ℂ V) (c x : ℂ) : ℕ :=
  nullity (factor A ((x-c)/2))

theorem spectrumAt_self (h : Stable A U) (c : ℂ) {x : ℂ} (he : x ≠ c) :
    spectrumAt (part h.image) c x = spectrumAt (part h) c x :=
  self_retained h (div_ne_zero (sub_ne_zero.mpr he) two_ne_zero)

theorem spectrumAt_pair (h : Stable A U) (c a : ℂ) {x : ℂ} (hp : x ≠ c+2*a)
    (hq : x ≠ 2*c-(c+2*a)) :
    spectrumAt (part ((h.shifted a).shifted (-a))) c x = spectrumAt (part h) c x := by
  have ha : (x-c)/2 ≠ a := fun e ↦ hp (by linear_combination 2*e)
  have hb : (x-c)/2 ≠ -a := fun e ↦ hq (by linear_combination 2*e)
  exact (nullity_retained (h.shifted a) hb).trans (nullity_retained h ha)

end FiniteHilbert.Terminal.Quadrics
