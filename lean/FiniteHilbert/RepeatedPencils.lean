import FiniteHilbert.TernaryAdjugate
import FiniteHilbert.PencilGram
import FiniteHilbert.PencilTwin
import FiniteHilbert.ChainLabels

/-! Diagonal pencils whose first two eigenvalues coincide. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics
open Congruence RegularPencil

def diagPair (z : ℂ) := pencil ⟨1,0,0,0,1,0,0,1,0,1⟩ ⟨0,0,0,0,0,0,0,1,0,z⟩

theorem repeated_regular (z : ℂ) : Regular (tensor (diagPair z)) first := by
  apply regular_of
  intro x hx
  have h₀ := hx ![1,0,0,0]
  have h₁ := hx ![0,1,0,0]
  have h₂ := hx ![0,0,1,0]
  have h₃ := hx ![0,0,0,1]
  simp [diagPair,tensor_pencil,Gram.form] at h₀ h₁ h₂ h₃
  funext i
  fin_cases i
  exacts [h₀,h₁,h₂,h₃]

theorem repeated_fits (z : ℂ) :
    Fits (diagPair z) [(0,1),(0,1),(1,1),(z,1)] := by
  refine (chains1111 0 0 1 z).fits (repeated_regular z) fun x y ↦ ?_
  simp [chain1111,diagPair,tensor_pencil,Gram.form]

theorem three_model : law (diagPair 2) ∈ orbit (discrete 3) :=
  Fits.row (i := 3) (repeated_fits 2)

theorem repeated_eight : law (diagPair 1) ∈ orbit (discrete 8) :=
  Fits.row (i := 8) (repeated_fits 1)

def repeatedMatrix (z a b : ℂ) : Mat := diagonal ![a,a,a+b,a+z*b]

theorem presents_repeated (z : ℂ) : Presents (diagPair z) (repeatedMatrix z) := by
  intro x y a b
  simp [repeatedMatrix,diagPair,tensor_pencil,Gram.form,dotProduct,mulVec,Fin.sum_univ_four,
    diagonal_apply]
  ring

theorem cofactors (a b c d : ℂ) :
    (diagonal (![a,b,c,d] : Vec 4)).adjugate =
      diagonal ![b*c*d,a*c*d,a*b*d,a*b*c] := by
  rw [adjugate_diagonal]
  apply congrArg (fun v : Vec 4 ↦ Matrix.diagonal v)
  funext i
  fin_cases i
  · erw [show (Finset.univ : Finset (Fin 4)).erase 0 = {1,2,3} by decide]
    simp
    ring
  · erw [show (Finset.univ : Finset (Fin 4)).erase 1 = {0,2,3} by decide]
    simp
    ring
  · erw [show (Finset.univ : Finset (Fin 4)).erase 2 = {0,1,3} by decide]
    simp
    ring
  · erw [show (Finset.univ : Finset (Fin 4)).erase 3 = {0,1,2} by decide]
    simp
    ring

end FiniteHilbert.Segre.Four
