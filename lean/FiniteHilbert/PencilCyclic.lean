import FiniteHilbert.PencilDeterminantMap
import FiniteHilbert.PencilFixedOrder

/-! The largest quaternary pencil in each determinant fibre. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Four

open scoped Classical

def cyclic : TerminalQuartic.Vertex → Classes [1,4,2]
  | .pure => discrete 4
  | .triple => discrete 1
  | .double => discrete 2
  | .regular t => if h : t = some TerminalQuartic.special then discrete 0 else generic ⟨t,h⟩

theorem hasDet_cyclic (v : TerminalQuartic.Vertex) : HasDet (cyclic v) v := by
  cases v with
  | pure => exact hasDet_discrete 4
  | triple => exact hasDet_discrete 1
  | double => exact hasDet_discrete 2
  | regular t =>
    rw [cyclic]
    split
    · subst t
      exact hasDet_discrete 0
    exact hasDet_generic ⟨t,by assumption⟩

def key : Fin 4 → Fin 12 := ![4,1,2,0]

theorem cyclic_type (k : Fin 4) : cyclic (quarticType k) = discrete (key k) := by
  fin_cases k
  · rfl
  · rfl
  · rfl
  change cyclic (.regular (some TerminalQuartic.special)) = discrete 0
  simp [cyclic]

theorem discrete_iff (i j : Fin 12) : discrete i ≤ discrete j ↔ Under (reg i) (reg j) := by
  rw [← fixed_reg,← fixed_reg, fixed_iff]

theorem HasDet.greatest {x : Classes [1,4,2]} {v : TerminalQuartic.Vertex} (h : HasDet x v) :
    x ≤ cyclic v := by
  rcases (regular_classes x).mp h.regular with ⟨i,rfl⟩|⟨s,rfl⟩
  · rw [h.unique (hasDet_discrete i),cyclic_type,discrete_iff]
    exact (by decide : ∀ j, Under (reg j) (reg (key (kind j)))) i
  rw [h.unique (hasDet_generic s),cyclic,dif_neg s.property]

theorem cyclic_mono : Monotone cyclic := by
  have h1 (t : Option ℂ) : discrete 1 ≤ cyclic (.regular t) := by
    rw [cyclic]
    split
    · exact merge01
    exact generic_to_one _
  intro v w h
  change TerminalQuartic.Below v w at h
  rcases h with rfl|rfl|⟨rfl,t,rfl⟩|⟨rfl,rfl⟩
  · exact le_rfl
  · cases w with
    | pure => exact le_rfl
    | triple => exact merge14
    | double => exact merge24
    | regular t => exact merge14.trans (h1 t)
  · exact h1 t
  simpa [cyclic] using merge02

end FiniteHilbert.Segre.Four
