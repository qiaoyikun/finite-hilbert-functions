import FiniteHilbert.CompanionAxes

/-! Read the four squares in the companion and compare all products with the diagonal pencil. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {c s u : Vec 4} {A B : Vec 2} {w x y : ℂ}

def directions (A B : Vec 2) (w : ℂ) : Fin 4 → Vec 2 := ![A,B,A+B,A+w • B]

theorem direction (c : Vec 4) (A B : Vec 2) (w : ℂ) (i : Fin 4) :
    change c A B (Pencil.p w i) = Quad.right 4 2 (directions A B w i) := by
  fin_cases i <;> simp [Pencil.p,directions,change_a,change_b]

theorem scaled_product (u c : Vec 4) (z r : Vec 6) :
    tensor (Diagonal.pencil u) (takeInputs c z) (takeInputs c r) =
      ∑ i : Fin 4, (z (Pencil.idx i) * r (Pencil.idx i)) • (c i ^ 2 • ![1,u i]) := by
  rw [Diagonal.tensor_eq]
  funext k
  rw [Finset.sum_apply]
  fin_cases k <;> simp [dotProduct,takeInputs] <;>
    refine Finset.sum_congr rfl (fun i _ ↦ ?_) <;> ring

theorem change_product (he : ∀ i, directions A B w i = c i^2 • ![1,u i])
    (z r : Vec 6) : change c A B (Pencil.law w z r) =
      law (Diagonal.pencil u) (change c A B z) (change c A B r) := by
  rw [Pencil.law_apply,map_sum,law_apply,change_front,change_front]
  change _ = Quad.right 4 2 (tensor (Diagonal.pencil u) (takeInputs c z) (takeInputs c r))
  rw [scaled_product,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul,direction,he]

end FiniteHilbert.Segre.Four.Chart
