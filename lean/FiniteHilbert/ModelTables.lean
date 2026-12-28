import FiniteHilbert.ModelCoordinates
import FiniteHilbert.BinaryFormTables

/-! Reject nonroots and output both integral multiplication tables at any rational root. -/
open FiniteHilbert.BinaryForms HilbertModality
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {d : ℕ} {hd : 2 ≤ d} {φ : K →+* ℂ}
variable {A : Classes (relations d)} {C : Classes (outputs d)} {Y : Grid K} {z : K}

variable {B W : Grid ℚ} {r : ℚ} {s : ℕ} {P : Tables} {b : ℕ → ℚ}

def modelTables? (d : ℕ) (B : Grid ℚ) (r : ℚ) : Option (ℕ × Tables) :=
  if value B r = 0 then formTables? d (coordinates d B r) else none

theorem ModelTable.tables_none (h : ModelTable hd A C (send (Rat.castHom ℂ) B)) :
    modelTables? d B r = none ↔ value B r ≠ 0 := by
  rw [modelTables?]
  split
  · rename_i he
    obtain ⟨hb,_⟩ := h.realizes he
    simp only [formTables?,Option.map_eq_none_iff,pivot_failure hd (Rat.castHom ℂ),hb,he,
      ne_eq,not_true_eq_false]
  exact iff_of_true rfl ‹_›

theorem ModelTable.tables (h : ModelTable hd A C (send (Rat.castHom ℂ) B))
    (he : modelTables? d B r = some (s,P)) :
    value B r = 0 ∧ s ≤ d ∧ P.relation.Represents A ∧ P.output.Represents C := by
  rw [modelTables?] at he
  split at he
  · rename_i hz
    obtain ⟨_,hs,_,_,hr,ho⟩ := formTables_correct hd he
    obtain ⟨_,ha,hc⟩ := h.realizes hz
    exact ⟨hz,hs,ha ▸ hr,hc ▸ ho⟩
  cases he

theorem ModelTable.tables_exist (h : ModelTable hd A C (send (Rat.castHom ℂ) B))
    (he : value B r = 0) :
    ∃ s P, modelTables? d B r = some (s,P) ∧ s ≤ d ∧
      P.relation.Represents A ∧ P.output.Represents C := by
  obtain ⟨⟨s,P⟩,hs⟩ := Option.ne_none_iff_exists'.mp (mt h.tables_none.mp (not_not.mpr he))
  exact ⟨s,P,hs,(h.tables hs).2⟩

theorem ModelTable.tables_linear (h : ModelTable hd A C (send (Rat.castHom ℂ) B))
    (he : height B = 1) :
    ∃ s P, modelTables? d B (-entry B 0 0) = some (s,P) ∧
      P.relation.Represents A ∧ P.output.Represents C := by
  obtain ⟨s,P,hs,_,hp⟩ := h.tables_exist (h.linear_root he)
  exact ⟨s,P,hs,hp⟩

theorem ModelTable.unique {C' : Classes (outputs d)}
    (h : ModelTable hd A C (send (Rat.castHom ℂ) B))
    (g : ModelTable hd A C' (send (Rat.castHom ℂ) W)) :
    B = W ∧ ∀ r, modelTables? d B r = modelTables? d W r := by
  have he := send_injective _ ((h.complete g).1.mpr rfl)
  exact ⟨he,fun r ↦ congrArg (fun Z ↦ modelTables? d Z r) he⟩

theorem ModelTable.recognize {A' : Classes (relations d)} {C' : Classes (outputs d)}
    {U : Grid K} (h : ModelTable hd A C (send φ Y)) (g : ModelTable hd A' C' (send φ U))
    {w : K} (hz : value Y z = 0) (hw : value U w = 0)
    (he : readVector d Y z = readVector d U w) :
    A = A' ∧ C = C' ∧ Y = U := by
  have hh := h.realizes hz
  have he' : coordinates d Y z = coordinates d U w := by simp only [coordinates,he]
  rw [he'] at hh
  obtain ⟨_,ha,_⟩ := hh
  obtain ⟨_,ha',_⟩ := g.realizes hw
  have hx := ha.symm.trans ha'
  exact ⟨hx,(h.complete g).2.mp ((h.complete g).1.mpr hx),
    send_injective _ ((h.complete g).1.mpr hx)⟩

end FiniteHilbert.Moments
