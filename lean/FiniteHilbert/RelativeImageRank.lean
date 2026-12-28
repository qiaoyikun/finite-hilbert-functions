import FiniteHilbert.RankDrops

/-!
# Comparing dimensions after quotienting by the images of two operators
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem kernel_model (U : Submodule ℂ V) : ∃ P : Module.End ℂ V, LinearMap.ker P = U := by
  obtain ⟨g,hg⟩ := U.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr U.mkQ_surjective)
  have hi : Function.Injective g := Function.LeftInverse.injective
    (show Function.LeftInverse U.mkQ g from fun x ↦ DFunLike.congr_fun hg x)
  exact ⟨g.comp U.mkQ,(LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hi)).trans
    U.ker_mkQ⟩

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem map_rank (U : Submodule ℂ V) (L : V →ₗ[ℂ] W) :
    finrank ℂ (U.map L) + finrank ℂ (U ⊓ LinearMap.ker L : Submodule ℂ V) =
      finrank ℂ U := by
  have he := (L.comp U.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← U.finrank_map_subtype_eq,Submodule.map_comap_subtype] at he
  exact he

theorem quotient_drop (U R : Submodule ℂ V) (X S : Submodule ℂ W)
    (L : V →ₗ[ℂ] W) (hl : ∀ x ∈ U, L x ∈ X)
    (hr : ∀ x, L x ∈ S → x ∈ R) :
    finrank ℂ (S ⊓ X : Submodule ℂ W) + finrank ℂ U ≤
      finrank ℂ X + finrank ℂ (R ⊓ U : Submodule ℂ V) := by
  have he := map_rank U (S.mkQ.comp L)
  have hs := map_rank X S.mkQ
  have ha : U.map (S.mkQ.comp L) ≤ X.map S.mkQ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hl x hx,rfl⟩
  have hb : LinearMap.ker (S.mkQ.comp L) ≤ R := by
    rw [LinearMap.ker_comp,S.ker_mkQ]
    exact fun x hx ↦ hr x hx
  rw [S.ker_mkQ,inf_comm X S] at hs
  rw [inf_comm R U]
  have := Submodule.finrank_mono ha
  have := Submodule.finrank_mono (inf_le_inf_left U hb)
  omega

end FiniteHilbert.Terminal.Quadrics
