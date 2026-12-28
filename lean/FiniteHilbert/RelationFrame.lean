import FiniteHilbert.FlowCoordinates
import FiniteHilbert.StabilizerRank
import FiniteHilbert.GenericFrame

/-!
# A free choice of basis for terminal equations

The ordered basis satisfies the matrix differential equation attached
to each linear field in the stabilizer.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial FiniteHilbert.Presentation
open FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {H : HF} {r : ℕ}

variable {a : Space H}

def frame (b : Basis (Fin r) ℂ (relations a)) (i : Fin r) :
    Forms (embDim H) (lastDegree H) := (b i).val

theorem frame_solution (h : Shape H r) (b : Basis (Fin r) ℂ (relations a))
    {T : Square (embDim H)} (ht : T ∈ stabilizer a) :
    ∃ U : Square r, frame b ∈ solutions (fieldMap _ T) U (lastDegree H) := by
  choose g hg using fun i ↦ invariant h ht (b i)
  refine ⟨fun i j ↦ b.repr (g i) j,fun i ↦ ?_⟩
  let p := (Terminal.Forms H).subtype.comp (relations a).subtype
  change fieldMap _ T (b i).val.val = ∑ j, b.repr (g i) j • p (b j)
  rw [hg]
  exact (congrArg p (b.sum_repr (g i))).symm.trans
    (by rw [map_sum]; simp only [map_smul])

theorem independent_frame (k : Subfield ℂ) [Countable k] (h : Shape H r)
    (a : Space H) {B : Set ℂ} (hB : B.Finite) :
    ∃ (b : Basis (Fin r) ℂ (relations a))
      (j : Fin r → ↥(Exponents (embDim H) (lastDegree H))),
      trSize k (B ∪ Set.range fun p : Fin r × Fin r ↦
        formCoeffs _ _ (frame b p.2) (j p.1)) = trSize k B + r^2 := by
  letI := Fintype.ofEquiv _ (multisetEquiv (embDim H) (lastDegree H))
  let f := (formCoeffs (embDim H) (lastDegree H)).comp (relations a).subtype
  have hi : Function.Injective f := fun _ _ he ↦ Subtype.ext (coeffs_injective _ _ he)
  obtain ⟨b,j,hb⟩ := independent_basis (V := ↥(relations a))
    (ι := ↥(Exponents (embDim H) (lastDegree H))) k hB f hi (relations_dim h a)
  exact ⟨b,j,hb⟩

end FiniteHilbert.Terminal.Flow
