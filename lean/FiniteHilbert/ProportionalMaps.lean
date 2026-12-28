import FiniteHilbert.MovingPlane

/-!
# Collinearity modulo a fixed subspace

Two linear maps with pointwise dependent values are proportional
if the first is onto a space of dimension at least two.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem outside [FiniteDimensional ℂ V] (S : Submodule ℂ V)
    (h : finrank ℂ S < finrank ℂ V) : ∃ x, x ∉ S := by
  obtain ⟨x,hx⟩ := S.exists_of_finrank_lt h
  exact ⟨x,by simpa using hx 1 one_ne_zero⟩

theorem proportional [FiniteDimensional ℂ Y] (f g : V →ₗ[ℂ] Y)
    (hf : Function.Surjective f) (hd : 2 ≤ finrank ℂ Y)
    (h : ∀ x, f x ≠ 0 → g x ∈ Submodule.span ℂ {f x}) :
    ∃ t : ℂ, ∀ z, g z = t • f z := by
  obtain ⟨v,hv⟩ := outside (⊥ : Submodule ℂ Y) (by rw [finrank_bot]; omega)
  obtain ⟨x,rfl⟩ := hf v
  rw [Submodule.mem_bot] at hv
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (h x hv)
  let S := Submodule.span ℂ {f x}
  have hx : f x ∈ S := Submodule.mem_span_singleton_self _
  have he (z : V) (hz : f z ∉ S) : g z = a • f z := by
    have hz' : f z ≠ 0 := fun h0 ↦ hz (h0.symm ▸ S.zero_mem)
    have hn : f (x+z) ≠ 0 := by
      rw [map_add]
      intro he
      exact hz ((eq_neg_of_add_eq_zero_right he).symm ▸ S.neg_mem hx)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h z hz')
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h _ hn)
    rw [map_add,map_add,smul_add,← ha,← hb] at hc
    have he : (b-c) • f z = (c-a) • f x := by
      rw [sub_smul,sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ (a • f x),← hc])
    have hb' : b = c := by
      by_contra hne
      exact hz ((S.smul_mem_iff (sub_ne_zero.mpr hne)).mp
        (he.symm ▸ S.smul_mem _ hx))
    rw [hb',sub_self,zero_smul] at he
    have hc' := sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hv)
    rw [← hb,hb',hc']
  obtain ⟨w,hw⟩ := outside S (by exact (finrank_span_singleton hv).trans_lt (by omega))
  obtain ⟨y,rfl⟩ := hf w
  refine ⟨a,fun z ↦ ?_⟩
  by_cases hz : f z ∈ S
  · have hzy : f (z+y) ∉ S := by
      rw [map_add]
      intro hzy
      exact hw (by simpa using S.sub_mem hzy hz)
    have hr := he (z+y) hzy
    rw [map_add,map_add,smul_add,he y hw] at hr
    exact add_right_cancel hr
  exact he z hz

end FiniteHilbert.Terminal.Cubic
