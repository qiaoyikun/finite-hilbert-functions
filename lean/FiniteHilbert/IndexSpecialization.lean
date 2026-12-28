import FiniteHilbert.KroneckerRowMatrix
import FiniteHilbert.QuadraticNullity
import FiniteHilbert.KroneckerClassCriterion

/-! All simultaneous row defect inequalities hold in the unmarked quotient. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}

def indexDefect (x : Classes [1,n,2]) (j : ℕ) := excess (presentation x).choose j

theorem Presents.defect_eq (h : Presents L H x) (j : ℕ) : indexDefect x j = excess L j := by
  obtain ⟨r,R,g⟩ := (presentation x).choose_spec
  exact ((g.perm h).map (fun k ↦ j-k)).sum_eq

theorem defect_spec (ha : law A ∈ orbit x) (j : ℕ) :
    indexDefect x j = defect (tensor A) j := by
  obtain ⟨L,r,H,h⟩ := decomposition A
  exact (Presents.defect_eq (L := L) (H := H) ⟨A,ha,h⟩ j).trans (total_defect h j).symm

theorem defect_closed (n j b : ℕ) :
    IsClosed {x : Classes [1,n,2] | b ≤ indexDefect x j} := by
  apply closed_nullity (fun x ↦ indexDefect x j) (rowMatrix n j)
  intro x P hp
  rw [row_kernel]
  exact defect_spec hp j

theorem defect_mono (h : y ≤ x) (j : ℕ) : indexDefect x j ≤ indexDefect y j :=
  ((Moduli.specializes_iff x y).mpr h).mem_closed (defect_closed n j (indexDefect x j))
    (Nat.le_refl (indexDefect x j))

theorem excess_le (hx : Presents L H x) (hy : Presents M R y) (h : y ≤ x) (j : ℕ) :
    excess L j ≤ excess M j := by
  rw [← hx.defect_eq,← hy.defect_eq]
  exact defect_mono h j

end FiniteHilbert.Segre.Kronecker
