import FiniteHilbert.ModelChart

/-! The reindexed field conjugates of a split chart over a finite
extension form a finite set. Retain the lists projectively equivalent
in order to the original one. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

theorem chart_finite (hE : FiniteDimensional L E)
    (hc : coefficientField E.toSubfield v = E.toSubfield) : (conjugates L v).Finite := by
  apply conjugates_finite_iff.mpr
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  apply isIntegral_trans (A := E)
  apply IsAlgebraic.isIntegral
  change IsAlgebraic E.toSubfield _
  rw [← mem_algebraic_iff]
  apply algebraic_of_finite ((reorderings v).finite_toSet.image (fun w ↦ w i))
  intro σ hσ
  obtain ⟨π,hπ⟩ := (fixes_coefficientField.mp
    (show Fixes (coefficientField E.toSubfield v) ∅ σ from hc.symm ▸ hσ)).2
  exact ⟨σ ∘ v,mem_reorderings.mpr ⟨π,hπ⟩,rfl⟩

def charts (L : Subfield ℂ) (u v : Vec d) : Set (Vec d) :=
  {w | u ∈ images w ∧ ∃ σ, Fixes L ∅ σ ∧ w ∈ reorderings (σ ∘ v)}

theorem mem_charts (hv : v ∈ images u) (L : Subfield ℂ) : v ∈ charts L u v :=
  ⟨images.inverse hv,_,Fixes.refl L ∅,mem_reorderings.mpr ⟨Equiv.refl _,rfl⟩⟩

theorem charts_finite (u : Vec d) (hf : (conjugates L v).Finite) :
    (charts L u v).Finite := by
  refine (hf.biUnion (fun w _ ↦ (reorderings w).finite_toSet)).subset ?_
  rintro w ⟨_,σ,hs,hw⟩
  exact Set.mem_iUnion₂.mpr ⟨_,⟨σ,hs,rfl⟩,hw⟩

def shift (M : Change u σ) (w : Vec d) : Vec d := (σ ∘ w) ∘ M.perm.symm

theorem shift_injective (M : Change u σ) : Function.Injective (shift M) := by
  intro a b he
  funext i
  apply σ.injective
  simpa [shift] using congrFun he (M.perm i)

theorem shift_mem (M : Change u σ) (hs : Fixes L ∅ σ) (hw : w ∈ charts L u v) :
    shift M w ∈ charts L u v := by
  obtain ⟨hw,τ,ht,he⟩ := hw
  constructor
  · have h₁ : σ ∘ u ∈ images (σ ∘ w) := by
      rw [← invariant_eq,invariant_map,invariant_map,invariant_eq.mpr hw]
    have h₂ : u ∘ M.perm ∈ images (σ ∘ u) :=
      (descent (RingHom.id ℂ) _ _).mpr ⟨_,_,_,_,M.nonzero,M.action⟩
    have h := reindex (images.trans h₁ h₂) M.perm.symm
    rwa [show (u ∘ M.perm) ∘ M.perm.symm = u from
      funext fun i ↦ congrArg u (M.perm.apply_symm_apply i)] at h
  obtain ⟨π,rfl⟩ := mem_reorderings.mp he
  exact ⟨_,ht.trans hs,mem_reorderings.mpr ⟨M.perm.symm.trans π,rfl⟩⟩

end FiniteHilbert.BinaryForms.Ordered
