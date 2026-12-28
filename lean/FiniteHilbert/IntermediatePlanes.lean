import FiniteHilbert.TerminalTrunc

/-!
# Interpolating between two linear subspaces by dimension
-/
noncomputable section
open Module
namespace FiniteHilbert.Terminal

variable {r : ℕ}

variable {V U : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

theorem intermediate {S T : Submodule ℂ V} (hst : S ≤ T)
    (hs : finrank ℂ S ≤ r) (ht : r ≤ finrank ℂ T) :
    ∃ B : Submodule ℂ V, S ≤ B ∧ B ≤ T ∧ finrank ℂ B = r := by
  induction r,hs using Nat.le_induction with
  | base => exact ⟨S,le_rfl,hst,rfl⟩
  | succ r _ ih =>
    obtain ⟨B,hb,hb',hB⟩ := ih (by omega)
    have hlt : B < T := lt_of_le_of_ne hb' (by rintro rfl; omega)
    obtain ⟨x,hx,hx'⟩ := SetLike.exists_of_lt hlt
    have hne : x ≠ 0 := fun h ↦ hx' (h.symm ▸ B.zero_mem)
    let L := Submodule.span ℂ {x}
    have hu : B < B ⊔ L := lt_of_le_not_ge le_sup_left fun h ↦
      hx' ((Submodule.span_singleton_le_iff_mem _ _).mp (le_sup_right.trans h))
    refine ⟨B ⊔ L,hb.trans le_sup_left,
      sup_le hb' ((Submodule.span_singleton_le_iff_mem _ _).mpr hx),?_⟩
    have hf := Submodule.finrank_lt_finrank_of_lt hu
    have hh := Submodule.finrank_sup_add_finrank_inf_eq B L
    have he : finrank ℂ L = 1 := finrank_span_singleton hne
    omega

theorem kernel_bound (f : V →ₗ[ℂ] U) (h : r + finrank ℂ U ≤ finrank ℂ V) :
    r ≤ finrank ℂ (LinearMap.ker f) := by
  have := f.finrank_range_add_finrank_ker
  have := Submodule.finrank_le (LinearMap.range f)
  omega

end FiniteHilbert.Terminal
