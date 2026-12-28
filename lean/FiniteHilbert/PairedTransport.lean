import FiniteHilbert.PairedCoordinates
import FiniteHilbert.PairedSlots

/-! Move an independent weighted configuration into antipodal
position. Conjugating the field action transports the obstruction back. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

theorem TrivialSymmetry.map (hu : TrivialSymmetry u) (τ : ℂ ≃+* ℂ) :
    TrivialSymmetry (τ ∘ u) := by
  intro π h
  have he : invariant (τ ∘ u) = invariant (τ ∘ (u ∘ π)) := invariant_eq.mpr h
  rw [invariant_map,invariant_map] at he
  have hp : invariant u = invariant (u ∘ π) :=
    funext fun i ↦ τ.injective (congrFun he i)
  exact congrArg (τ ∘ ·) (hu π (invariant_eq.mp hp))

theorem Antipodal.transport (h : Antipodal σ (τ ∘ u)) :
    Antipodal ((τ.trans σ).trans τ.symm) u := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨π,fun i ↦ τ.injective ?_⟩
  rw [map_mul,RingEquiv.trans_apply,RingEquiv.apply_symm_apply,map_neg,map_one]
  exact hπ i

theorem ExcludesMinusOne.transport (h : ExcludesMinusOne σ) (τ : ℂ ≃+* ℂ) :
    ExcludesMinusOne ((τ.trans σ).trans τ.symm) := by
  intro z hz
  have he := congrArg τ hz
  rw [map_mul,RingEquiv.trans_apply,RingEquiv.apply_symm_apply,map_neg,map_one] at he
  exact h _ he

theorem EvenWeights.transport (he : EvenWeights u) (hu : IndependentSupport k u) :
    ∃ τ, Fixes k ∅ τ ∧ Antipodal conjugation (τ ∘ u) := by
  obtain ⟨e,hw⟩ := he.pairs
  have hi := AlgebraicIndependent.comp hu e e.injective
  have ha := trSize_available k (Set.finite_range _)
    (B := Set.range ((fun z : Set.range u ↦ z.val) ∘ e))
  rw [(family_rank _ _).mpr hi] at ha
  obtain ⟨a,hr,h⟩ := real_family ha
  have hp := paired_independent h
  obtain ⟨τ,hτ,hf⟩ := conjugate_family hi hp
  have hu' : τ ∘ u = paired a ∘ e.symm ∘ slot u := by
    funext i
    rw [← hf]
    simp [slot]
  refine ⟨τ,hτ,?_⟩
  rw [hu']
  exact antipodal_slots hw (paired_conjugation hr hp.ne_zero)

theorem EvenWeights.obstruction (he : EvenWeights u) (hu : IndependentSupport k u)
    (hk : k ≤ realBase) :
    ∃ σ, Fixes k ∅ σ ∧ ExcludesMinusOne σ ∧ Antipodal σ u := by
  obtain ⟨τ,hτ,h⟩ := he.transport hu
  have hc : Fixes k ∅ conjugation := ⟨fun z hz ↦ conjugation_fixes.1 _ (hk hz),by simp⟩
  exact ⟨_,(hτ.trans hc).trans hτ.symm,conjugation_excludes.transport τ,h.transport⟩

end FiniteHilbert.BinaryForms.Ordered
