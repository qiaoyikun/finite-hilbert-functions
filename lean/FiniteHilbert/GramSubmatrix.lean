import FiniteHilbert.MinorSamples
import FiniteHilbert.GramEvaluation

/-! Determinants of ordinary submatrices, with scalar extension verified entrywise. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R] {k r : ℕ}

abbrev Mat (R : Type) (k : ℕ) := Matrix (Fin k) (Fin k) R

def det₂ (M : Mat R 2) := M 0 0 * M 1 1 - M 0 1 * M 1 0

def det₃ (M : Mat R 3) :=
  M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 -
  M 0 1 * M 1 0 * M 2 2 + M 0 1 * M 1 2 * M 2 0 +
  M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0

def entry (A B : Gram R) (x y : R) : Mat R 4 :=
  Matrix.of fun i j ↦ x*A.matrix i j + y*B.matrix i j

def read (A B : Gram R) (D : Mat R k → R) (J : Fin r → Fin k → Fin 4)
    (p : Fin r × Fin r) (x y : R) := D ((entry A B x y).submatrix (J p.1) (J p.2))

variable (φ : R →+* ℂ) (A B : Gram R)

noncomputable def systemOf := pencil (A.map φ) (B.map φ)

theorem map_matrix (i j : Fin 4) : φ (A.matrix i j) = (A.map φ).matrix i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem map_entry (i j : Fin 4) (x y : R) :
    φ (entry A B x y i j) = point (φ x) (φ y)
      (tensor (systemOf φ A B) (basisVector i) (basisVector j)) := by
  simp [entry,map_matrix,systemOf,tensor_pencil,point_apply,Gram.matrix_apply]

theorem map_read {D : Mat R k → R} (hd : ∀ M, M.det = D M)
    (J : Fin r → Fin k → Fin 4) (p : Fin r × Fin r) (x y : R) :
    φ (read A B D J p x y) = coord (systemOf φ A B) J p (point (φ x) (φ y)) := by
  rw [read,← hd,RingHom.map_det]
  unfold coord minor
  congr 1
  ext i j
  exact map_entry φ A B _ _ _ _

end FiniteHilbert.Segre.Four.Probe
