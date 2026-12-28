import FiniteHilbert.ExtendPairs

/-!
# Replacing a single pair of a maximal moving list

Shift the operator so that its image lies in U + A U. For each
hyperplane L of U we can replace the omitted pair by z, A z with
z outside U + A U, provided A z does not belong to L + A L.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

theorem Moves.shift (h : Moves A U) (t : ℂ) : Moves (A - t • 1) U := by
  intro x hx he
  apply h x hx
  change A x - t • x ∈ U at he
  simpa only [sub_add_cancel] using U.add_mem he (U.smul_mem t hx)

theorem Moves.shift_back (h : Moves (A - t • 1) U) : Moves A U := by
  intro x hx he
  exact h x hx (U.sub_mem he (U.smul_mem t hx))

theorem shift_span (A : Module.End ℂ V) (U : Submodule ℂ V) (t : ℂ) :
    U ⊔ U.map (A - t • 1) = U ⊔ U.map A := by
  have h (D : Module.End ℂ V) (z : ℂ) : U ⊔ U.map (D - z • 1) ≤ U ⊔ U.map D := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨-(z • x),U.neg_mem (U.smul_mem z hx),D x,⟨x,hx,rfl⟩,
      by rw [add_comm,← sub_eq_add_neg]; rfl⟩
  refine le_antisymm (h A t) ?_
  simpa only [neg_smul,sub_neg_eq_add,sub_add_cancel] using h (A-t • 1) (-t)

theorem replace_pair {L : Submodule ℂ V} (hl : Moves A L) {z : V}
    (hs : L ⊔ L.map A ≤ U) (hz : z ∉ U) (hu : A z ∈ U)
    (hb : A z ∉ L ⊔ L.map A) : Moves A (L ⊔ Submodule.span ℂ {z}) := by
  let R := L ⊔ L.map A
  have hn : R.mkQ z ≠ 0 := fun he ↦ hz (hs ((Submodule.Quotient.mk_eq_zero R).mp he))
  apply hl.enlarge hn
  intro he
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have hm : c • z - A z ∈ R := by
    apply (Submodule.Quotient.mk_eq_zero R).mp
    change R.mkQ _ = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact hc
  have hc0 : c = 0 := by
    by_contra hne
    exact hz ((U.smul_mem_iff hne).mp (by simpa using U.add_mem (hs hm) hu))
  rw [hc0,zero_smul] at hc
  exact hb ((Submodule.Quotient.mk_eq_zero R).mp hc.symm)

theorem last_line {P S : Submodule ℂ V} (h : P ≤ S) {z : V} (hz : z ∉ S)
    {x : V} (hx : x ∈ S) (he : x ∈ P ⊔ Submodule.span ℂ {z}) : x ∈ P := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp he
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  by_cases ha : a = 0
  · rwa [ha,zero_smul,add_zero]
  exact (hz ((S.smul_mem_iff ha).mp (by simpa using S.sub_mem hx (h hv)))).elim

end FiniteHilbert.Terminal.Cubic
