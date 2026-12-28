import FiniteHilbert.MarkedSelection
import FiniteHilbert.SmallMarkings

/-! Over every subfield, test definition by the table entries when a mark descends. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

def FieldTest (A : Classes (relations d)) (C : Classes (outputs d)) (Y : Grid ℂ) :=
  ∀ L : Subfield ℂ, (HasForm L A ↔ entries Y ⊆ (L : Set ℂ)) ∧
    (HasForm L C ↔ entries Y ⊆ (L : Set ℂ))

theorem ModelTable.criterion (h : ModelTable hd A C Y)
    (hf : ∀ k : Subfield ℂ, HasForm (moduliField k A) A ∧ HasForm (moduliField k A) C) :
    FieldTest A C Y := by
  intro L
  have hm : moduliField L A = moduliField L C := (h.relation.moduli _).trans (h.output.moduli _).symm
  have he (hs : entries Y ⊆ (L : Set ℂ)) : moduliField L A = L := by
    refine le_antisymm ?_ (base_le_moduliField _ _)
    rw [h.relation.moduli L]
    exact IntermediateField.adjoin_le_subfield _ _ (by rintro _ ⟨x,rfl⟩; exact x.property) hs
  have hu (hs : entries Y ⊆ (L : Set ℂ)) : HasForm L A ∧ HasForm L C := he hs ▸ hf L
  exact ⟨⟨fun ha ↦ (h.over L).trans (moduliField_le_of_form le_rfl ha),fun hs ↦ (hu hs).1⟩,
    ⟨fun hc ↦ (h.over L).trans (hm.trans_le (moduliField_le_of_form le_rfl hc)),fun hs ↦ (hu hs).2⟩⟩

theorem ModelTable.by_mark [DecidableEq K] (h : ModelTable hd A C (send φ B))
    (hm : 0 < m) (hn : m ≤ d) (ha : selectRoot d B m = some a) :
    FieldTest A C (send φ B) :=
  h.criterion fun k ↦ ((h.select hm hn ha).2 k).2

theorem Represents.four_test {S : System d K} [DecidableEq K] (h : Represents φ S u)
    (hd : 2 ≤ d) (hs : S.score ≤ 4) :
    FieldTest ((relationDiagram hd).map (-u)) ((outputDiagram hd).map (-u)) (send φ S.model.2) := by
  apply (h.table hd).criterion
  rw [h.score,← distinct_neg u] at hs
  exact fun k ↦ Marked.four_forms hd k hs

end FiniteHilbert.Moments
