import FiniteHilbert.ModelChoices

/-! A canonical mark whenever a linear factor occurs, in particular for small support. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

def firstMark? (d : ℕ) (B : Grid K) := (available d B).head?

theorem ModelTable.first_mark (h : ModelTable hd A C (send φ B))
    (ha : firstMark? d B = some (m,a)) :
    0 < m ∧ m ≤ d ∧ value B a = 0 ∧ FieldTest A C (send φ B) ∧
      ∀ k : Subfield ℂ, let M := moduliField k A
        φ a ∈ M ∧ HasForm M A ∧ HasForm M C := by
  obtain ⟨hm,hn,hs⟩ := mem_available.mp (List.mem_of_mem_head? ha)
  have he := h.select hm hn hs
  exact ⟨hm,hn,he.1,h.by_mark hm hn hs,he.2⟩

theorem Represents.first_mark {S : System d K} (h : Represents φ S u) (hd : 2 ≤ d)
    (hs : S.score ≤ 4) : ∃ m a, firstMark? d S.model.2 = some (m,a) := by
  rw [h.score,← distinct_neg u] at hs
  have ne := four_available h.least.1 h.packet (by omega) hs
  obtain ⟨⟨m,a⟩,he⟩ := Option.ne_none_iff_exists'.mp (mt List.head?_eq_none_iff.mp ne)
  exact ⟨m,a,he⟩

theorem ModelTable.first_tables {R : Grid ℚ} {z : ℚ}
    (h : ModelTable hd A C (send (Rat.castHom ℂ) R))
    (hz : firstMark? d R = some (m,z)) :
    ∃ s P, modelTables? d R z = some (s,P) ∧ s ≤ d ∧
      P.relation.Represents A ∧ P.output.Represents C :=
  h.tables_exist (h.first_mark hz).2.2.1

theorem automatic_tables (hd : 2 ≤ d) {b : ℕ → ℚ} {S : System d ℚ}
    (hs : prepare d b = some S) (hn : S.score ≤ 4) :
    ∃ (hb : full (suffix d) (Rat.castHom ℂ ∘ b) ≠ 0), ∃ m z s P,
      firstMark? d S.model.2 = some (m,z) ∧ modelTables? d S.model.2 z = some (s,P) ∧
      P.relation.Represents (atForm hd _ hb) ∧
      P.output.Represents ((duality hd).dual (atForm hd _ hb)) := by
  obtain ⟨_,u,hu,_⟩ := prepare_correct hd (Rat.castHom ℂ) hs
  obtain ⟨m,z,hz⟩ := hu.first_mark hd hn
  obtain ⟨hb,h⟩ := form_model hd (Rat.castHom ℂ) hs
  obtain ⟨s,P,he,_,hr⟩ := h.first_tables hz
  exact ⟨hb,m,z,s,P,hz,he,hr⟩

end FiniteHilbert.Moments
