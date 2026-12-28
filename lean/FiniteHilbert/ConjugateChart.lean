import FiniteHilbert.FixedPresentation
import FiniteHilbert.ConjugateDegree

/-!
# A test in any word chart for an ideal to be defined over a subfield

Changing the scalar field acts entry by entry on word coordinates.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Presentation

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {H : HF} (σ : ℂ ≃+* ℂ)

variable {p : Space H} {u : Marks H} {q : QuotMap H}

def twistChart (q : QuotMap H) : QuotMap H :=
  (twist σ (QuotIndex H)).toLinearMap.comp (q.comp (truncTwist σ H).symm.toLinearMap)

theorem twistChart_apply (q : QuotMap H) (x : Trunc H) :
    twistChart σ q (truncAut σ H x) = twist σ _ (q x) := by
  change twist σ _ (q ((truncTwist σ H).symm (truncTwist σ H x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem Normalized.twisted (h : Normalized p u q) :
    Normalized (twistPoint σ p) (truncAut σ H ∘ u) (twistChart σ q) := by
  constructor
  · intro i
    rw [Function.comp_apply,twistChart_apply,h.1,twist_basis]
  intro y
  obtain ⟨x,rfl⟩ := (truncAut σ H).surjective y
  rw [twistChart_apply,map_eq_zero_iff _ (twist σ _).injective,h.2]
  exact (mem_transport σ p.J x).symm

theorem twistChart_coords (q : QuotMap H) (i : ChartIndex H) :
    coords (twistChart σ q) i = σ (coords q i) := by
  have he := twistChart_apply σ q (wordValue H i.1)
  rw [truncAut_word] at he
  exact congrFun he i.2

theorem Normalized.twist_eq (h : Normalized p u q) (hp : twistPoint σ p = p)
    (hu : ∀ i, truncAut σ H (u i) = u i) :
    twistChart σ q = q := by
  have ht := h.twisted σ
  rw [hp,show truncAut σ H ∘ u = u from funext hu] at ht
  exact ht.unique h

variable {k : Subfield ℂ} {w : QuotIndex H → Word H}

theorem Normalized.coordinate_mem (h : Normalized p (wordValue H ∘ w) q)
    (hp : StableOver k p) {x : Trunc H} (hx : ∀ τ, Fixes k ∅ τ → truncAut τ H x = x)
    (i : QuotIndex H) : q x i ∈ k := by
  refine fixed_iff_mem.mp fun τ hτ ↦ ?_
  have he := twistChart_apply τ q x
  rw [hx τ hτ,h.twist_eq τ (hp τ hτ) (fun i ↦ truncAut_word τ (w i))] at he
  exact congrFun he.symm i

theorem Normalized.stable_iff (h : Normalized p (wordValue H ∘ w) q) :
    StableOver k p ↔ Set.range (coords q) ⊆ k := by
  constructor
  · rintro hp _ ⟨i,rfl⟩
    exact h.coordinate_mem hp (fun τ _ ↦ truncAut_word τ i.1) i.2
  intro hc τ hτ
  apply Space.ext
  refine chart_ideal_unique (z := coords q) (h.twisted τ).2 ?_ h.2 (fun _ _ ↦ rfl)
  intro v i
  exact (hτ.1 _ (hc ⟨(v,i),rfl⟩)).symm.trans (twistChart_coords τ q (v,i)).symm

end FiniteHilbert.Presentation
