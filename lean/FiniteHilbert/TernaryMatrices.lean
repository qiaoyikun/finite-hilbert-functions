import FiniteHilbert.SingularPadding

/-! Twice the polar matrices of the eight ternary normal forms, with a zero final row. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

open SingularPencil.FourVariables

def ternaryZ : Fin 8 → MatrixPair :=
  let xy : Gram ℤ := ⟨0,1,0,0,0,0,0,0,0,0⟩
  let xx : Gram ℤ := ⟨2,0,0,0,0,0,0,0,0,0⟩
  let mixed : Gram ℤ := ⟨0,0,1,0,2,0,0,0,0,0⟩
  ![⟨xy,⟨2,0,0,0,2,0,0,2,0,0⟩⟩, ⟨xy,⟨2,0,0,0,0,0,0,2,0,0⟩⟩,
    ⟨xy,⟨0,0,0,0,0,0,0,2,0,0⟩⟩, ⟨xy,mixed⟩, ⟨xx,mixed⟩,
    ⟨xy,⟨0,0,1,0,0,0,0,0,0,0⟩⟩, ⟨xx,⟨0,0,0,0,2,0,0,0,0,0⟩⟩, ⟨xx,xy⟩]

theorem ternary_value (i : Fin 8) (v : Vec 4) :
    ((ternaryZ i).A.map Int.cast |>.form v v, (ternaryZ i).B.map Int.cast |>.form v v) =
      (2 : ℂ) • Pencils.shape i (v 0,v 1,v 2) := by
  fin_cases i <;> simp [ternaryZ,Gram.map,Gram.form,Pencils.shape,Prod.smul_mk] <;>
    first | ring1 | (constructor <;> ring)

theorem ternary_integral (i : Fin 8) :
    law (ternaryZ i).realize ∈ orbit (old i) := by
  obtain ⟨A,_,ha,h⟩ := Pencils.output_witness i
  apply MatrixPair.of_squares (extended_orbit h) (by norm_num : (2 : ℂ) ≠ 0)
  intro v
  rw [tensor_pull,LinearMap.id_apply]
  apply Pencils.two.injective
  rw [map_smul]
  have he := ha (Conics.coords (dropLast v))
  rw [LinearEquiv.symm_apply_apply] at he
  change _ = (2 : ℂ) • Pencils.two (A (mul 3 (dropLast v) (dropLast v)))
  rw [he]
  exact ternary_value i v

end FiniteHilbert.Segre.Four
