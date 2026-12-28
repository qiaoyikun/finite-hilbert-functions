import FiniteHilbert.RelationFields
import FiniteHilbert.SingleBinaryZ

/-!
# Integral tables for the complementary quartic
-/

open HilbertModality FiniteHilbert.IntegralTable FiniteHilbert.Descent
namespace FiniteHilbert.TerminalQuartic.Relation

def terms (c : ℕ → ℤ) : Entry (SingleBinary.Index 4) :=
  term (-(4*c 1)) (lastIndex 0) ++ term (-(6*c 2)) (lastIndex 1) ++
    term (-(4*c 3)) (lastIndex 2) ++ term (-c 4) (lastIndex 3)

def tableZ (l : Label) : IntegralTable := SingleBinary.tableZ 4 (terms l.entries)

theorem eval_terms {q : Q} {l : Label} (he : ∀ i, (l.entries i : ℂ) = q.coeff i) :
    eval basis (terms l.entries) = replacement q.coeff := by
  simp [terms,replacement,he,add_assoc]

theorem table_correct (l : Label) : (tableZ l).Represents (diagram l.vertex) := by
  obtain ⟨q,h,hn,he⟩ := l.normalized
  change (tableZ l).Represents (pair.dual (TerminalQuartic.diagram l.vertex))
  rw [locus_eq h hn]
  exact SingleBinary.tableZ_correct (terms l.entries) basis (replacement q.coeff)
    (eval_terms he) (locus h hn).property

theorem integral_iff (v : Vertex) : HasForm ℤ (diagram v) ↔ v.value ∈ (⊥ : Subfield ℂ) := by
  refine ⟨fun h ↦ (hasForm_iff _ v).mp (h.extend (⊥ : Subfield ℂ)),fun hv ↦ ?_⟩
  obtain ⟨l,rfl⟩ := label_exists _ hv
  exact hasForm_of_sparse (table_correct l).sparse

theorem integral_dual (a : Classes H) : HasForm ℤ (pair.dual a) ↔ HasForm ℤ a := by
  obtain ⟨v,rfl⟩ := TerminalQuartic.diagram.surjective a
  exact (integral_iff v).trans (TerminalQuartic.integral_iff v).symm

theorem integral_labels (a : Classes K) :
    HasForm ℤ a ↔ ∃! l : Label, (tableZ l).Represents a := by
  constructor
  · obtain ⟨v,rfl⟩ := diagram.surjective a
    intro h
    obtain ⟨l,rfl⟩ := label_exists v ((integral_iff _).mp h)
    exact ⟨l,table_correct l,fun m hm ↦ Label.injective
      (diagram.injective ((table_correct m).unique hm))⟩
  rintro ⟨l,h,_⟩
  exact hasForm_of_sparse h.sparse

end FiniteHilbert.TerminalQuartic.Relation
