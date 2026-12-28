import FiniteHilbert.VariableHankel
import FiniteHilbert.CarriedBlocks

/-! Multivariate families of pairs and their quadratic products. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.RegularPencil FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n d : ℕ} {L M : Blocks ℂ} {P : Pair V} {Q : Pair W}
variable {F : Vec n → Pair V} {G : Vec n → Pair W} {ι : ℂ → Fin n}

def Varies (F : Vec n → Pair V) :=
  (∀ x y, PolyOn id fun v ↦ (F v).base x y) ∧
    ∀ x y, PolyOn id fun v ↦ (F v).next x y

theorem varies_row (L : Blocks ℂ) (ι : ℂ → Fin n) :
    Varies (fun v : Vec n ↦ hankelPair (rowPoly L (v ∘ ι)) (size L)) :=
  ⟨hankel_poly L ι _ 0,hankel_poly L ι _ 1⟩

theorem Varies.sum (hf : Varies F) (hg : Varies G) :
    Varies (fun v ↦ (F v).sum (G v)) :=
  ⟨fun x y ↦ (hf.1 x.1 y.1).add (hg.1 x.2 y.2),
   fun x y ↦ (hf.2 x.1 y.1).add (hg.2 x.2 y.2)⟩

theorem Varies.standard (hf : Varies F) (e : Vec d ≃ₗ[ℂ] V)
    (x y : Vec d) (i : Fin 2) :
    PolyOn id (fun v ↦ tensor ((F v).projection e) x y i) := by
  simp only [Pair.tensor_eq]
  fin_cases i
  · exact hf.1 _ _
  · exact hf.2 _ _

end FiniteHilbert.Segre.Collision
