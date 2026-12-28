import FiniteHilbert.RationalDegree
import FiniteHilbert.RationalWeights
import FiniteHilbert.SimpleMarkingDegree

/-!
# Every multiplicity profile has a rational example attaining all the bounds

The example may be taken with rational monic parameters. Both algebras
then have integral tables even when every marked vector needs an extension.
-/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Moments Descent Polynomial
variable {t m n : ℕ}

local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

theorem rational_profile (hd : 2 ≤ d) (u : Vec d) :
    ∃ (v : Vec d) (b : ℕ → ℚ), SameBlocks u v ∧ MaximalMarks ℚ₀ v ∧
      Rat.castHom ℂ ∘ b = splitParameters v ∧
      (tableReport d b).relation.Represents ((relationDiagram hd).map v) ∧
      (tableReport d b).output.Represents ((outputDiagram hd).map v) ∧
      HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v) ∧
      markingDegree ℚ₀ v = profileBound u ∧
      ∀ m, 0 < weightCount u m → weightDegree ℚ₀ v m = weightBound u m := by
  obtain ⟨v,hv,h⟩ := maximal_marks (k := ℚ₀) u fun _ ↦ rational_degree
  obtain ⟨b,hb,hr,ho,ha,hc⟩ := rational_tables_of_coefficients hd h.coefficients
  refine ⟨v,b,hv,h,hb,hr,ho,ha,hc,(h.unrestricted hd).trans hv.profile.bound.symm,?_⟩
  intro m hm
  rw [hv.profile.2] at hm
  exact (h.prescribed hd hm).trans (hv.profile.weightBound_eq m).symm

theorem rational_simple (hd : 2 ≤ d) (hs : 5 ≤ d) :
    ∃ (v : Vec d) (b : ℕ → ℚ), distinct v = d ∧ Rat.castHom ℂ ∘ b = splitParameters v ∧
      HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v) ∧
      moduliField ℚ₀ ((relationDiagram hd).map v) = ℚ₀ ∧
      markingDegree ℚ₀ v = d ∧ ¬ HasMark ℚ₀ v ∧
      ∀ t, Separates v t → ∀ i, (minpoly ℚ₀ (sample v t i)).natDegree = d := by
  let u : Vec d := fun i ↦ (i.val : ℂ)
  obtain ⟨v,b,hv,h,hb,_,_,ha,hc,_⟩ := rational_profile hd u
  have hi : Function.Injective v :=
    fun i j he ↦ Fin.ext (Nat.cast_injective (R := ℂ) ((hv i j).mpr he))
  obtain ⟨he,hn,ht⟩ := h.simple hs hi
  exact ⟨v,b,simple_support hi,hb,ha,hc,h.moduli hd,he,hn,fun _ h' ↦ (ht _ h').2⟩

end FiniteHilbert.BinaryForms
