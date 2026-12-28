import FiniteHilbert.SignedInverse
import FiniteHilbert.SignedPowers
import FiniteHilbert.SignedLabels
import FiniteHilbert.QuarticScaling
import FiniteHilbert.FormUpper

/-!
# Realization and uniqueness for every valid signed quartic
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

def chart (p : Point) : Locus H := ⟨law p.unit,mem _⟩

theorem chart_iff (X : Classes H) (hp : p.valid) (ha : p.form.a ≠ 0) :
    Has X.out.val p ↔ X = ofLaw (chart p) := by
  rw [eq_ofLaw_iff]
  have hm := Moves.unit ha
  constructor
  · intro h
    obtain ⟨x,y,hxy⟩ := (h.moves hm).presented rfl
    exact (isomorphic_iff_lawOrbit (rep_models X) (hxy.models X.out.property)).mp ⟨AlgEquiv.refl⟩
  intro h
  exact (inverse X.out.property (hm.valid hp) rfl
    (Parameters.change_model (rep_models X) h)).moves hm.symm

theorem exists_unique (hp : p.valid) : ∃! X : Classes H, Has X.out.val p := by
  obtain ⟨t,ht⟩ := TerminalQuartic.nonzero_chart hp.1
  have hm := Moves.shear p t
  have he (X : Classes H) : Has X.out.val p ↔ X = ofLaw (chart (p.shear t)) := by
    rw [← chart_iff X (hm.valid hp) ht]
    exact ⟨fun h ↦ h.moves hm,fun h ↦ h.moves hm.symm⟩
  exact ⟨_,(he _).mpr rfl,fun X ↦ (he X).mp⟩

def Vertex.algebra (v : Vertex) : Classes H := (exists_unique v.valid).choose

theorem Vertex.has (v : Vertex) : Has v.algebra.out.val v.point :=
  (exists_unique v.valid).choose_spec.1

theorem Vertex.eq_iff (v : Vertex) (X : Classes H) :
    X = v.algebra ↔ Has X.out.val v.point :=
  ⟨fun h ↦ h.symm ▸ v.has,fun h ↦ (exists_unique v.valid).unique h v.has⟩

end FiniteHilbert.BinaryPencil
