import FiniteHilbert.RepresentativeBounds
import FiniteHilbert.TableSystem

/-!
# Modality as the least number of parameters for polynomial normal forms

The rational coefficients depend only on the free parameters.
A root of one monic equation determines a multiplication table by
polynomial evaluation. Roots can repeat a class but never a table
in a fixed fibre. Each class occurs at a unique parameter tuple.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli FiniteHilbert.Codes
namespace FiniteHilbert.Parameters

variable {H : HF} {m N : ℕ}

def outputs (c : DataIndex (Tensor H) N → ℂ) : Set (Table H) :=
  {x | ∃ t, (rootPolynomial c).eval t = 0 ∧ output c t = x}

structure NormalForms (H : HF) (m : ℕ) where
  bound : ℕ
  data : (Fin m → ℂ) → DataIndex (Tensor H) bound → ℂ
  rational : PiecewiseRational ⊥ (fun u ↦ {data u})
  describes : ∀ u, Describes (data u) (outputs (H := H) (data u))
  valid : ∀ u t, (rootPolynomial (data u)).eval t = 0 →
    ∃ a : Classes H, Encodes (output (data u) t) a
  cover : ∀ a : Classes H, ∃! u, ∃ t, (rootPolynomial (data u)).eval t = 0 ∧
    Encodes (output (data u) t) a

theorem LinearParameters.normal_forms (p : LinearParameters H m) :
    Nonempty (NormalForms H m) := by
  obtain ⟨N,c,hc,hs⟩ := p.table_system
  have he (u) : p.tables u = outputs (H := H) (c u) := Set.ext ((hs u).1.mem_iff)
  have hf (u) (a : Classes H) :
      (∃ t, (rootPolynomial (c u)).eval t = 0 ∧ Encodes (output (c u) t) a) ↔
        p.project a = u := by
    rw [← p.tables_class,he]
    exact ⟨fun ⟨t,ht,h⟩ ↦ ⟨_,⟨t,ht,rfl⟩,h⟩,
      by rintro ⟨_,⟨t,ht,rfl⟩,h⟩; exact ⟨t,ht,h⟩⟩
  refine ⟨⟨N,c,hc,fun u ↦ by rw [← he]; exact (hs u).1,?_,?_⟩⟩
  · intro u t ht
    have hx := (hs u).1.bijective.1 (show t ∈ {t | (rootPolynomial (c u)).eval t = 0} from ht)
    obtain ⟨a,_,ha⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨a,encodes_iff_tables.mpr ha.1⟩
  intro a
  exact ⟨_,(hf (p.project a) a).mpr rfl,fun u hu ↦ ((hf u a).mp hu).symm⟩

theorem NormalForms.upper (F : NormalForms H m) : ModalityAtMost H m := by
  apply modality_of_tables (R := fun u ↦ outputs (H := H) (F.data u))
    (graph_of_system F.rational F.describes).constructible (fun u ↦ (F.describes u).finite)
  intro a
  obtain ⟨u,⟨t,ht,h⟩,_⟩ := F.cover a
  exact ⟨u,_,⟨t,ht,rfl⟩,h⟩

theorem modality_normal_forms_iff (H : HF) (m : ℕ) :
    ModalityAtMost H m ↔ Nonempty (NormalForms H m) := by
  rw [← linearParameters_iff]
  exact ⟨fun ⟨p⟩ ↦ p.normal_forms,fun ⟨F⟩ ↦ (linearParameters_iff H m).mpr F.upper⟩

end FiniteHilbert.Parameters
