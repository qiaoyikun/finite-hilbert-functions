import FiniteHilbert.GeneratorChange
import FiniteHilbert.FixedPresentation

/-!
# A generator tuple over the ground field gives an invariant ideal
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} {t : Param H} {p : Space H} {k : Subfield ℂ}

theorem truncAut_plus (σ : ℂ ≃+* ℂ) (x : Trunc H) :
    truncAut σ H x ∈ plusIdeal H ↔ x ∈ plusIdeal H := by
  have he := truncAut_power σ H 1
  rw [pow_one] at he
  exact (congrArg (truncAut σ H x ∈ ·) he).symm.to_iff.trans (mem_map_equiv _)

theorem Param.commutes (t : Param H) (σ : ℂ ≃+* ℂ)
    (hl : conjugate σ t.b.val = t.b.val)
    (hg : ∀ i, σ (generatorData t.L i) = generatorData t.L i) (x : Trunc H) :
    t.L (truncAut σ H x) = twist σ _ (t.L x) := by
  let M : BottomMap H := (twist σ (Fin (radicalDim H))).symm.toLinearMap.comp
    (t.L.comp (truncTwist σ H).toLinearMap)
  have he (z) : twist σ _ (M z) = t.L (truncAut σ H z) :=
    (twist σ _).apply_symm_apply _
  have hc : Compatible H t.b.val M := by
    intro a ha b hb
    apply (twist σ _).injective
    rw [he,← conjugate_mul,hl,he,he,map_mul,
      t.compat _ ((truncAut_plus σ _).mpr ha) _ ((truncAut_plus σ _).mpr hb)]
  have hf (i : Option (Fin (embDim H))) : M (i.elim 1 (varT H)) = t.L (i.elim 1 (varT H)) := by
    have hi : truncAut σ H (i.elim 1 (varT H)) = i.elim 1 (varT H) := by
      cases i with
      | none => exact map_one _
      | some j => exact truncAut_var σ j
    apply (twist σ _).injective
    rw [he,hi]
    exact funext fun j ↦ (hg (i,j)).symm
  have hm := hc.ext t.compat (fun i ↦ hf (some i)) (hf none)
  rw [← he,hm]

theorem Maps.stable (h : Maps t p) (hb : Set.range (lawCoordinates t.b.val) ⊆ k)
    (hg : Set.range (generatorData t.L) ⊆ k) : StableOver k p := by
  intro σ hσ
  have hl : conjugate σ t.b.val = t.b.val := by
    apply lawCoordinates_injective
    rw [coord_conjugate]
    exact funext fun i ↦ hσ.1 _ (hb (Set.mem_range_self i))
  refine (point_fixed_iff _ _).mpr fun x ↦ ?_
  rw [← h.kernel,← h.kernel,wide_eq_zero_iff,wide_eq_zero_iff,truncAut_plus,
    t.commutes σ hl (fun i ↦ hσ.1 _ (hg (Set.mem_range_self i))),
    map_eq_zero_iff _ (twist σ _).injective]

end FiniteHilbert.Presentation
