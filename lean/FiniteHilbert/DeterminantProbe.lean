import FiniteHilbert.GramSubmatrix

/-! An executable determinant and the top minor of the complex law. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

open SingularPencil

def det₄ {R : Type} [CommRing R] (M : Mat R 4) :=
  ∑ j : Fin 4, (-1 : R)^j.val * M 0 j * det₃ (M.submatrix Fin.succ j.succAbove)

theorem det₄_correct {R : Type} [CommRing R] (M : Mat R 4) : det₄ M = M.det := by
  rw [Matrix.det_succ_row_zero]
  unfold det₄
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.det_fin_three]; rfl

noncomputable def top (P : Projection 4 2) : Forms 2 := minor P basisVector basisVector

theorem top_eq (P : Projection 4 2) (z : Dual ℂ (Vec 2)) :
    top P z = (LinearMap.toMatrix' (readMember 4 z (law P))).det := by
  unfold top minor
  congr 1
  ext i j
  exact (read_entry P z i j).symm

theorem top_det (P : Projection 4 2) (x y : ℂ) :
    top P (point x y) = detAt 4 (law P) x y :=
  top_eq P _

theorem map_det {R : Type} [CommRing R] (φ : R →+* ℂ) (A B : Gram R) (x y : R) :
    φ (det₄ (entry A B x y)) = top (systemOf φ A B) (point (φ x) (φ y)) := by
  rw [det₄_correct,RingHom.map_det]
  unfold top minor
  congr 1
  ext i j
  exact map_entry φ A B i j x y

end FiniteHilbert.Segre.Four.Probe
