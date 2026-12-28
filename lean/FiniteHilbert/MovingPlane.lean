import FiniteHilbert.CubicEquation

/-!
# Independent pairs for a linear operator

A plane U moves freely if u in U and A u in U imply u = 0.
Equivalently a basis of U and its images form an independent list.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

def Moves (A : Module.End ℂ V) (U : Submodule ℂ V) : Prop :=
  ∀ x ∈ U, A x ∈ U → x = 0

theorem Moves.project (h : Moves A U) :
    ∃ P : V →ₗ[ℂ] U, (∀ x ∈ U, P x = 0) ∧ ∀ u : U, P (A u.val) = u := by
  let f := U.mkQ.comp (A.comp U.subtype)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    have he : A u.val ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hu
    exact Subtype.ext (h _ u.property he)
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g.comp U.mkQ,fun x hx ↦ ?_,fun u ↦ DFunLike.congr_fun hg u⟩
  rw [LinearMap.comp_apply,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero U).mpr hx,map_zero]

theorem Moves.union_rank [FiniteDimensional ℂ V] (h : Moves A U) :
    finrank ℂ (U ⊔ U.map A : Submodule ℂ V) = 2 * finrank ℂ U := by
  have hi : Function.Injective (A.comp U.subtype) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    exact Subtype.ext (h u.val u.property ((show A u.val = 0 from hu).symm ▸ U.zero_mem))
  have he := LinearMap.finrank_range_of_inj hi
  rw [LinearMap.range_comp,Submodule.range_subtype] at he
  have hd : Disjoint U (U.map A) := by
    apply Submodule.disjoint_def.mpr
    rintro _ hz ⟨v,hv,rfl⟩
    rw [h v hv hz,map_zero]
  have hh := Submodule.finrank_sup_add_finrank_inf_eq U (U.map A)
  rw [hd.eq_bot,finrank_bot,add_zero,he,← two_mul] at hh
  exact hh

structure Splitting (A : Module.End ℂ V) (U W Z : Submodule ℂ V) : Prop where
  middle : U ⊔ Z = W
  landing : Z ≤ W.comap A
  whole : W ⊔ U.map A = ⊤
  rankW : finrank ℂ U + finrank ℂ W = finrank ℂ V
  rankZ : finrank ℂ U + finrank ℂ Z = finrank ℂ W

theorem Moves.split [FiniteDimensional ℂ V] (h : Moves A U) :
    ∃ W Z, Splitting A U W Z := by
  obtain ⟨P,h0,h1⟩ := h.project
  let W := LinearMap.ker P
  let Z := W ⊓ LinearMap.ker (P.comp A)
  have hu : U ≤ W := fun x hx ↦ h0 x hx
  have hp : LinearMap.range P = ⊤ :=
    LinearMap.range_eq_top.mpr fun u ↦ ⟨A u.val,h1 u⟩
  have hi : LinearMap.range ((P.comp A).comp W.subtype) = ⊤ :=
    LinearMap.range_eq_top.mpr fun u ↦ ⟨⟨u.val,hu u.property⟩,h1 u⟩
  refine ⟨W,Z,le_antisymm (sup_le hu inf_le_left) ?_,fun _ hx ↦ hx.2,
    top_unique ?_,?_,?_⟩
  · intro w hw
    let u := P (A w)
    refine Submodule.mem_sup.mpr ⟨u.val,u.property,w-u.val,⟨W.sub_mem hw (hu u.property),?_⟩,
      add_sub_cancel _ _⟩
    change P (A (w - u.val)) = 0
    rw [map_sub,map_sub,h1,sub_self]
  · intro x _
    let u := P x
    refine Submodule.mem_sup.mpr ⟨x - A u.val,?_,A u.val,⟨u.val,u.property,rfl⟩,
      sub_add_cancel _ _⟩
    change P (x - A u.val) = 0
    rw [map_sub,h1,sub_self]
  · have he := P.finrank_range_add_finrank_ker
    rw [hp,finrank_top] at he
    exact he
  · have he := ((P.comp A).comp W.subtype).finrank_range_add_finrank_ker
    rw [hi,finrank_top,LinearMap.ker_comp,← W.finrank_map_subtype_eq,
      Submodule.map_comap_subtype] at he
    exact he

end FiniteHilbert.Terminal.Cubic
