import FiniteHilbert.ModelChart
import FiniteHilbert.AuxiliaryChart
import FiniteHilbert.OrderPole

/-! A common auxiliary point fixed up to projective symmetry is
necessary and sufficient for both unmarked models. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

def FixedPole (L : Subfield ℂ) (u : Vec d) (x : ℂ) : Prop :=
  ∀ σ, Fixes L ∅ σ → ∃ π : Equiv.Perm (Fin d),
    pointed x (u ∘ π) ∈ images (σ ∘ pointed x u)

theorem fixed_of_model (h : HasForm L ((relationDiagram hd).map u)) :
    ∃ x : ℂ, x ≠ 0 ∧ FixedPole L u x := by
  obtain ⟨v,hv,hc⟩ := (chart_iff hd u L).mp h
  obtain ⟨n,x,hx,hp⟩ := pointed_chart (images.inverse hv)
  refine ⟨x,hx,fun σ hs ↦ ?_⟩
  obtain ⟨π,hπ⟩ := (fixes_coefficientField.mp
    (show Fixes (coefficientField L v) ∅ σ by rwa [hc])).2
  have he := (invariant_map σ _).trans (congrArg (σ ∘ ·) (invariant_eq.mpr hp))
  have h' := invariant_eq.mp (he.trans (invariant_map σ _).symm)
  rw [pointed_map σ (n : ℂ),map_natCast,hπ] at h'
  exact ⟨π,images.trans (images.inverse h') (pointed_permute hp π)⟩

theorem FixedPole.change (h : FixedPole L u x) (hs : Fixes L ∅ σ) :
    ∃ M : Change u σ, M.bot x ≠ 0 ∧ M.move x = x := by
  obtain ⟨π,hπ⟩ := h σ hs
  rw [pointed_map] at hπ
  obtain ⟨a,b,c,e,hn,he⟩ := (descent (RingHom.id ℂ) _ _).mp hπ
  let M : Change u σ := ⟨a,b,c,e,hn,π,fun i ↦ by simpa using he i.succ⟩
  have hx : M.top x = x * M.bot x := by simpa [M,Change.top,Change.bot] using he 0
  have hb : M.bot x ≠ 0 := fun hz ↦ M.top_ne hz (by rw [hx,hz,mul_zero])
  exact ⟨M,hb,(div_eq_iff hb).mpr hx⟩

theorem FixedPole.coordinates (h : FixedPole L u x) :
    Set.range (external u x) ⊆ (L : Set ℂ) := by
  rintro _ ⟨i,rfl⟩
  apply fixed_iff_mem.mp
  intro σ hs
  obtain ⟨M,hb,he⟩ := h.change hs
  have hf := M.external_eq hb
  rw [he] at hf
  exact congrFun hf.symm i

theorem fixed_iff (hd : 2 ≤ d) (L : Subfield ℂ) (u : Vec d) :
    HasForm L ((relationDiagram hd).map u) ↔ ∃ x : ℂ, x ≠ 0 ∧ FixedPole L u x := by
  refine ⟨fixed_of_model,?_⟩
  rintro ⟨x,_,hx⟩
  exact (Marked.models_at hd u x L hx.coordinates).1

theorem external_iff (hd : 2 ≤ d) (L : Subfield ℂ) (u : Vec d) :
    HasForm L ((relationDiagram hd).map u) ↔
      ∃ x : ℂ, x ≠ 0 ∧ Set.range (external u x) ⊆ (L : Set ℂ) := by
  constructor
  · intro h
    obtain ⟨x,hx,hp⟩ := fixed_of_model h
    exact ⟨x,hx,hp.coordinates⟩
  rintro ⟨x,_,hx⟩
  exact (Marked.models_at hd u x L hx).1

end FiniteHilbert.BinaryForms.Ordered
