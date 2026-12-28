import FiniteHilbert.PlaneRelationTable
import FiniteHilbert.PlaneOutputTable

/-! Read and write both integral tables, including on the singular locus. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
namespace FiniteHilbert.TernaryCubic.Input

open IntegralTable
def pivot (c : Data ℚ) := (ExactRank.pivot c).getD 0

def relations (c : Data ℚ) := (relationTable c (pivot c)).sparse

def outputs (c : Data ℚ) := (outputTable c).sparse

variable {c : Data ℚ} {l : Label}

theorem pivot_ne (hc : c ≠ 0) : c (pivot c) ≠ 0 := by
  obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp (mt ExactRank.pivot_none.mp hc)
  rw [pivot,hp,Option.getD_some]
  exact ExactRank.pivot_ne hp

theorem tables_correct (hz : equation c ≠ 0) :
    (relations c).Represents (relShape.point hz) ∧
    (outputs c).Represents (polarPair.dual (relShape.point hz)) :=
  ⟨(relation_correct (pivot_ne (equation_ne.mp hz)) hz).sparse,(output_correct hz).sparse⟩

theorem tables_iff (hc : c ≠ 0) :
    (classify c = some l ↔ (relations c).Represents (diagram l.vertex)) ∧
    (classify c = some l ↔ (outputs c).Represents (dualDiagram l.vertex)) := by
  have hz := equation_ne.mpr hc
  obtain ⟨hr,ho⟩ := tables_correct hz
  constructor
  · rw [classify_iff]
    exact ⟨fun ⟨_,he⟩ ↦ he ▸ hr,fun h ↦ ⟨hz,hr.unique h⟩⟩
  rw [dual_classify_iff]
  exact ⟨fun ⟨_,he⟩ ↦ he ▸ ho,fun h ↦ ⟨hz,ho.unique h⟩⟩

theorem Label.models (l : Label) :
    (relations l.model).Represents (diagram l.vertex) ∧
    (outputs l.model).Represents (dualDiagram l.vertex) := by
  have h : l.model ≠ 0 := mt classify_none.mpr (by simp [l.readback])
  exact ⟨(tables_iff h).1.mp l.readback,(tables_iff h).2.mp l.readback⟩

theorem Label.all_relations (a : Classes relH) :
    Descent.HasForm ℤ a ↔ ∃! l : Label, (relations l.model).Represents a := by
  rw [rel_complete]
  simp_rw [show ∀ l : Label, (relations l.model).Represents a ↔ diagram l.vertex = a from
    fun l ↦ ⟨fun h ↦ l.models.1.unique h,fun he ↦ he ▸ l.models.1⟩]

theorem Label.all_outputs (a : Classes outH) :
    Descent.HasForm ℤ a ↔ ∃! l : Label, (outputs l.model).Represents a := by
  rw [out_complete]
  simp_rw [show ∀ l : Label, (outputs l.model).Represents a ↔ dualDiagram l.vertex = a from
    fun l ↦ ⟨fun h ↦ l.models.2.unique h,fun he ↦ he ▸ l.models.2⟩]

end FiniteHilbert.TernaryCubic.Input
