import FiniteHilbert.ChartField
import FiniteHilbert.HeavyOrder
import FiniteHilbert.RationalForm

/-! An eligible mark above the threshold has exactly the same field
of moduli and the same fields of definition as its image. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}

theorem heavy_moduli (k : Subfield ℂ) (hD : Equivariant D)
    (hb : 2*n ≤ d) {x : Space n e} {A : Classes H} (h : Above D he x A) :
    moduliField k x = moduliField k A := by
  refine le_antisymm ?_ (moduli_le k hD h)
  intro z hz
  apply mem_moduliField.mpr
  intro σ hσ hA
  have ht := equivariant k hD he σ hσ x A h
  rw [hA] at ht
  exact mem_moduliField.mp hz σ hσ (heavy_above hb ht h)

theorem heavy_forget_moduli (k : Subfield ℂ) (hD : Equivariant D)
    (hb : 2*n ≤ d) (x : Punctured he) :
    moduliField k x.val = moduliField k (forget D he hn x) :=
  heavy_moduli D he k hD hb ((graph D he hn _ _).mp rfl)

theorem lift_form (L : Subfield ℂ) (hD : Equivariant D) (hb : 2*n ≤ d)
    (x : Punctured he) (h : HasForm L (forget D he hn x)) : HasForm L x.val := by
  apply (LongScalar.descends (lower n) he L x.val).mono
  rw [heavy_forget_moduli D he hn L hD hb]
  exact moduliField_le_of_form le_rfl h

theorem push_form (hd : 2 ≤ d) (x : Punctured he) (h : HasForm L x.val) :
    HasForm L (forget (relationDiagram hd) he hn x) ∧
      HasForm L (forget (outputDiagram hd) he hn x) := by
  obtain ⟨v,i,hi,hx,hr⟩ := (graph (relationDiagram hd) he hn x _).mp rfl
  have ho := (graph (outputDiagram hd) he hn x ((outputDiagram hd).map v)).mpr
    ⟨v,i,hi,hx,rfl⟩
  rw [hr,ho]
  exact chart_models he hd hi (hx ▸ h)

theorem heavy_forms (L : Subfield ℂ) (hd : 2 ≤ d) (hb : 2*n ≤ d) (x : Punctured he) :
    (HasForm L x.val ↔ HasForm L (forget (relationDiagram hd) he hn x)) ∧
    (HasForm L x.val ↔ HasForm L (forget (outputDiagram hd) he hn x)) :=
  ⟨⟨fun h ↦ (push_form he hn hd x h).1,
      lift_form _ he hn L (relation_equivariant hd) hb x⟩,
    ⟨fun h ↦ (push_form he hn hd x h).2,
      lift_form _ he hn L (output_equivariant hd) hb x⟩⟩

theorem heavy_integral (hd : 2 ≤ d) (hb : 2*n ≤ d) (x : Punctured he) :
    (HasForm ℤ x.val ↔ HasForm ℤ (forget (relationDiagram hd) he hn x)) ∧
    (HasForm ℤ x.val ↔ HasForm ℤ (forget (outputDiagram hd) he hn x)) := by
  simp only [integral_iff_rational,fieldRange_iff ℚ]
  exact heavy_forms he hn _ hd hb x

end FiniteHilbert.BinaryForms.Marked
