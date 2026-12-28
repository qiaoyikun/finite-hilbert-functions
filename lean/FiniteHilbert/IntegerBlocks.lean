import FiniteHilbert.IntegerPencils
import FiniteHilbert.PencilFourChain
import FiniteHilbert.TripleChain

/-! Integer matrices for a sum of two pieces and for the longer chains. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

def twinsZ (c d e f : ℤ) : MatrixPair :=
  ⟨⟨0,1,0,0,0,0,0,0,1,0⟩,⟨0,0,0,0,c,0,0,e,d,f⟩⟩

def tripleZ (d : ℤ) : MatrixPair :=
  ⟨⟨0,0,1,0,1,0,0,0,0,1⟩,⟨0,0,0,0,0,1,0,0,0,d⟩⟩

def fourthZ : MatrixPair :=
  ⟨⟨0,0,0,1,0,1,0,0,0,0⟩,⟨0,0,0,0,0,0,1,1,0,0⟩⟩

theorem twins_model (c d e f : ℤ) :
    (twinsZ c d e f).realize = twin 0 0 c d e f := by
  apply hom_ext
  intro x y
  change tensor (pencil _ _) x y = tensor (twin _ _ _ _ _ _) x y
  rw [tensor_pencil,tensor_twin]
  simp [twinsZ,Gram.map,Gram.form,hyper,lower,add_assoc]

theorem triple_model (d : ℤ) :
    (tripleZ d).realize = tri 0 0 0 d := by
  simp [tripleZ,MatrixPair.realize,tri,triA,triB,Gram.map]

theorem fourth_model : fourthZ.realize = four 0 0 := by
  simp [fourthZ,MatrixPair.realize,four,fourA,fourB,Gram.map]

end FiniteHilbert.Segre.Four
