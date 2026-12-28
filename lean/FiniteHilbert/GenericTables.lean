import FiniteHilbert.TableSystem
import FiniteHilbert.FactorOrbits
import FiniteHilbert.GenericLine
import FiniteHilbert.GenericSize

/-!
# One pair of rational formulas on a principal open set

For one parameter the same finite algebraic exceptional set works
for both the class equation and the table equation. If the number
of parameters is optimal then both degrees are positive.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Codes FiniteHilbert.Projection
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

/-- Coefficients for enumerating classes and for producing tables,
written as fixed tuples of rational functions in the free parameters. -/
structure Formulas (H : HF) (m : ℕ) where
  classes : ℕ
  tables : ℕ
  size : ℕ
  tableSize : ℕ
  c : Ratios ⊥ (Fin m) (DataIndex (Box (radicalDim H)) size)
  d : Ratios ⊥ (Fin m) (DataIndex (Tensor H) tableSize)

/-- The same values of u work simultaneously for both arrays.
The interpolation identities identify the actual classes and tables. -/
structure Applies (F : Formulas H m) (u : Fin m → ℂ) : Prop where
  regular : F.c.Regular u ∧ F.d.Regular u
  counts : (p.fibre u).ncard = F.classes ∧ (p.tables u).ncard = F.tables
  class_spec : Describes (F.c.value u) (code '' p.fibre u)
  class_eq : rootPolynomial (F.c.value u) = p.polynomial u
  class_values : ∀ a ∈ p.fibre u, output (F.c.value u) (p.lastValue a) = code a
  table_spec : Describes (F.d.value u) (p.tables u)
  table_eq : rootPolynomial (F.d.value u) = p.tablePolynomial u
  table_values : ∀ t, output (F.d.value u) t.val = (p.tablePairs u t).2.val

theorem generic_count :
    ∃ n, Generically ⊥ (fun u ↦ (p.fibre u).ncard = n) := by
  simpa only [Set.ncard_image_of_injective _ code_injective] using
    p.fibre_defined.generic_size (fun u ↦ (p.finite u).image _)

theorem formulas : ∃ F, Generically ⊥ (p.Applies F) := by
  obtain ⟨N,c,hc,hs⟩ := p.class_system
  obtain ⟨M,d,hd,ht⟩ := p.table_system
  obtain ⟨f,hf⟩ := hc.generic
  obtain ⟨g,hg⟩ := hd.generic
  obtain ⟨n,hn⟩ := p.generic_count
  obtain ⟨r,hr⟩ := p.tables_defined.generic_size p.tables_finite
  refine ⟨⟨n,r,N,M,f,g⟩,((hf.and hg).and (hn.and hr)).mono ?_⟩
  rintro u ⟨⟨⟨hf',he⟩,⟨hg',he'⟩⟩,hb⟩
  have h1 := hs u
  have h2 := ht u
  rw [← he] at h1
  rw [← he'] at h2
  exact ⟨⟨hf',hg'⟩,hb,h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2⟩

theorem generic_degrees {F : Formulas H m} (h : Generically ⊥ (p.Applies F)) :
    (0 < F.classes ↔ ModalityExactly H m) ∧ F.classes ≤ F.tables ∧
      F.tables ≤ F.classes * (lawSection (radicalDim H)).bound := by
  letI := prime_countable
  obtain ⟨u,hu⟩ := (available_tuple ⊥ m).mp (available_countable ⊥ m)
  obtain ⟨ha,hb⟩ := (h.independent hu).counts
  rw [← ha,← hb,Set.ncard_pos (show (p.fibre u).Finite from p.finite u)]
  exact ⟨(p.project_respects ⊥).generic_nonempty p.finite hu,
    p.classes_le_tables u,p.tables_bound u⟩

theorem line_formulas (q : LinearParameters H 1) (hm : ModalityExactly H 1) :
    ∃ (F : Formulas H 1) (s : Set ℂ), s.Finite ∧ (∀ t ∈ s, IsAlgebraic (⊥ : Subfield ℂ) t) ∧
      0 < F.classes ∧ F.classes ≤ F.tables ∧ ∀ u : Fin 1 → ℂ, u 0 ∉ s → q.Applies F u := by
  obtain ⟨F,h⟩ := q.formulas
  obtain ⟨s,hs,ha,he⟩ := h.line
  have hb := q.generic_degrees h
  exact ⟨F,s,hs,ha,hb.1.mpr hm,hb.2.1,he⟩

end FiniteHilbert.Parameters.LinearParameters
