import FiniteHilbert.GramEvaluation
import FiniteHilbert.QuarticVertices

/-! A symmetric linearization of every quartic in the rational normal form. -/
open HilbertModality Module LinearMap FiniteHilbert.SymSq
open FiniteHilbert.Congruence FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.Segre.Four

open TerminalQuartic

def linearA {R : Type} [CommRing R] (a : R) : Gram R :=
  ⟨-a,0,0,0,0,1,0,0,0,1⟩

def linearB {R : Type} [CommRing R] (b : R) : Gram R :=
  ⟨-4*b,0,1,0,-4,0,0,0,0,0⟩

noncomputable def linearization (a b : ℂ) := pencil (linearA a) (linearB b)

theorem linear_det {R : Type} [CommRing R] (a b s : R) :
    ((linearA a).matrix + s • (linearB b).matrix).det = a + 4*s*b + 4*s^3 := by
  rw [Matrix.det_succ_row _ 3,Fin.sum_univ_four]
  simp [linearA,linearB,Gram.matrix,Matrix.det_fin_three,Fin.succAbove]
  ring

theorem linear_value (a b s : ℂ) :
    detAt 4 (law (linearization a b)) 1 s = ((normal a b).shear s).a := by
  rw [linearization,det_matrix,one_smul,linear_det]
  simp [Q.shear,TerminalQuartic.normal]

theorem linear_surj (a b : ℂ) : Function.Surjective (linearization a b) := by
  intro z
  refine ⟨z 0 • mul 4 (basisVector 3) (basisVector 3) +
    z 1 • mul 4 (basisVector 0) (basisVector 2),?_⟩
  rw [map_add,map_smul,map_smul]
  change z 0 • tensor (pencil (linearA a) (linearB b)) _ _ +
    z 1 • tensor (pencil (linearA a) (linearB b)) _ _ = _
  rw [tensor_pencil,tensor_pencil,← Gram.matrix_apply,← Gram.matrix_apply,← Gram.matrix_apply,
    ← Gram.matrix_apply]
  funext i
  fin_cases i <;> simp [Gram.matrix,linearA,linearB]

end FiniteHilbert.Segre.Four
