import FiniteHilbert.ProportionalMaps

/-!
# Extending the list of moving pairs

If a plane U cannot be enlarged while keeping U and A U independent,
some scalar shift of A takes values in U + A U.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

theorem add_dimension [FiniteDimensional ℂ V] {x : V} (hx : x ∉ U) :
    finrank ℂ (U ⊔ Submodule.span ℂ {x} : Submodule ℂ V) = finrank ℂ U + 1 := by
  have h : Disjoint U (Submodule.span ℂ {x}) :=
    Submodule.disjoint_span_singleton.mpr (fun he ↦ (hx he).elim)
  have hn : x ≠ 0 := fun he ↦ hx (he.symm ▸ U.zero_mem)
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℂ {x})
  rwa [h.eq_bot,finrank_bot,add_zero,finrank_span_singleton hn] at he

theorem Moves.enlarge (h : Moves A U) {x : V}
    (hn : (U ⊔ U.map A).mkQ x ≠ 0)
    (hx : (U ⊔ U.map A).mkQ (A x) ∉ Submodule.span ℂ {(U ⊔ U.map A).mkQ x}) :
    Moves A (U ⊔ Submodule.span ℂ {x}) := by
  let S := U ⊔ U.map A
  have hu : U ≤ S := le_sup_left
  have hv : U.map A ≤ S := le_sup_right
  have hq (z : V) (hz : z ∈ S) : S.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
  intro y hy hay
  obtain ⟨u,hu',w,hw,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  obtain ⟨v,hv',z,hz,he⟩ := Submodule.mem_sup.mp hay
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc : c = 0 := by
    by_contra hne
    apply hx
    have hr := congrArg S.mkQ he
    rw [map_add,map_add,map_add,hq _ (hu hv'),hq _ (hv ⟨u,hu',rfl⟩),zero_add,zero_add,
      map_smul,map_smul,map_smul] at hr
    apply (Submodule.smul_mem_iff _ hne).mp
    exact Submodule.mem_span_singleton.mpr ⟨d,hr⟩
  simp only [hc,zero_smul,add_zero] at he ⊢
  have hr := congrArg S.mkQ he
  rw [map_add,hq _ (hu hv'),zero_add,map_smul,hq _ (hv ⟨u,hu',rfl⟩)] at hr
  rcases smul_eq_zero.mp hr with hd|hd
  · rw [hd,zero_smul,add_zero] at he
    exact h u hu' (he ▸ hv')
  · exact (hn hd).elim

variable [FiniteDimensional ℂ V]

def HasPlane (A : Module.End ℂ V) (k : ℕ) : Prop :=
  ∃ U : Submodule ℂ V, Moves A U ∧ finrank ℂ U = k

theorem Moves.maximal (h : Moves A U)
    (hd : 2 * finrank ℂ U + 2 ≤ finrank ℂ V)
    (hm : ¬ HasPlane A (finrank ℂ U + 1)) :
    ∃ t : ℂ, LinearMap.range (A - t • 1) ≤ U ⊔ U.map A := by
  let S := U ⊔ U.map A
  have hr : finrank ℂ S = 2 * finrank ℂ U := h.union_rank
  have hc : 2 ≤ finrank ℂ (V ⧸ S) := by
    have := S.finrank_quotient_add_finrank
    omega
  have hg (x : V) (hx : S.mkQ x ≠ 0) : S.mkQ (A x) ∈ Submodule.span ℂ {S.mkQ x} := by
    by_contra hne
    exact hm ⟨_,h.enlarge hx hne,add_dimension
      (fun hu ↦ hx ((Submodule.Quotient.mk_eq_zero S).mpr ((show U ≤ S from le_sup_left) hu)))⟩
  obtain ⟨t,ht⟩ := proportional S.mkQ (S.mkQ.comp A) S.mkQ_surjective hc hg
  refine ⟨t,?_⟩
  rintro _ ⟨v,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero S).mp
  change S.mkQ (A v - t • v) = 0
  rw [map_sub,map_smul,sub_eq_zero]
  exact ht v

theorem first_pair (hd : 2 ≤ finrank ℂ V) (hn : ¬ ∃ t : ℂ, A = t • 1) :
    HasPlane A 1 := by
  by_contra he
  have h : Moves A ⊥ := fun _ hx _ ↦ hx
  obtain ⟨t,ht⟩ := h.maximal (by simpa) (by simpa)
  rw [Submodule.map_bot,sup_bot_eq,le_bot_iff,LinearMap.range_eq_bot,sub_eq_zero] at ht
  exact hn ⟨t,ht⟩

end FiniteHilbert.Terminal.Cubic
