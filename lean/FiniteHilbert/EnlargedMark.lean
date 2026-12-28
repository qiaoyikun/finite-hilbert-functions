import FiniteHilbert.ChartAction
import FiniteHilbert.EnlargementAction

/-! The enlarged divisor is defined up to projective equivalence over
the base. Its chosen auxiliary mark is fixed over the extension. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {E : IntermediateField L ℂ} {n : ℕ}

theorem moduli_of_changes (hd : 2 ≤ d)
    (h : ∀ σ, Fixes L ∅ σ → Nonempty (Change u σ)) :
    moduliField L ((relationDiagram hd).map u) ≤ L := by
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  obtain ⟨M⟩ := h σ hσ
  apply (mem_moduliField.mp hz) σ hσ
  rw [Marked.twist,(relationDiagram hd).same]
  exact ⟨M.perm,(descent (RingHom.id ℂ) _ _).mpr ⟨_,_,_,_,M.nonzero,M.action⟩⟩

variable {r : ℕ} (e : Enlargement d ↥(charts L u v) r)
  {p : ↥(charts L u v) → ℂ}
  (hf : (charts L u v).Finite) (hs : 3 ≤ distinct u)
  (hp : ∀ t, pointed (p t) u ∈ images (pointed n t.val))

include hf hs hp

theorem enlarged_moduli (hL : moduliField k ((relationDiagram hd).map u) ≤ L) :
    moduliField L ((relationDiagram (hd.trans e.le)).map (enlarge e u p)) ≤ L := by
  apply moduli_of_changes
  intro σ hσ
  obtain ⟨M⟩ := change_of_fixes hL hσ
  exact ⟨extendChange e M (chartPerm hf M hσ) (shift_point hs hp M hσ)⟩

theorem enlarged_mark (hv : v ∈ images u)
    (hc : coefficientField E.toSubfield v = E.toSubfield) :
    Set.range (Marked.vector (enlarge e u p)
      (e (.inr (⟨v,mem_charts hv L⟩,0)))) ⊆ E := by
  let t : ↥(charts L u v) := ⟨v,mem_charts hv L⟩
  change Set.range (external (enlarge e u p) (enlarge e u p (e (.inr (t,0))))) ⊆ E
  rw [enlarge_right]
  rintro _ ⟨i,rfl⟩
  apply (fixed_iff_mem (k := E.toSubfield)).mp
  intro σ hσ
  have hl : Fixes L ∅ σ :=
    ⟨fun z hz ↦ hσ.1 _ (E.algebraMap_mem ⟨z,hz⟩),by simp⟩
  obtain ⟨M,ht⟩ := chart_fixes hv hc hσ hl
  have hm := shift_point hs hp M hl
  let N := extendChange e M (chartPerm hf M hl) hm
  have he := N.external_eq (x := p t) (hm t).1
  have hn : N.move (p t) = p t := (hm t).2.trans (congrArg p ht)
  rw [hn] at he
  exact congrFun he.symm i

end FiniteHilbert.BinaryForms.Ordered
