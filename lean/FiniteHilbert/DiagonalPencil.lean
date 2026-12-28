import FiniteHilbert.DiagonalRecord
import FiniteHilbert.SegreAlgebras

/-! The two diagonal forms and their multiplication table on the coordinate axes. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Diagonal

open scoped Classical
open Four
variable {n j : ℕ} {u : Vec n} {t : ℂ} {x y : Classes [1,n,2]}
open SymSq Congruence RegularPencil

def pairing (n : ℕ) : Vec n →ₗ[ℂ] Dual ℂ (Vec n) :=
  LinearMap.mk₂ ℂ (fun v w ↦ v ⬝ᵥ w)
    (fun _ _ _ ↦ add_dotProduct ..) (fun _ _ _ ↦ smul_dotProduct ..)
    (fun _ _ _ ↦ dotProduct_add ..) (fun _ _ _ ↦ dotProduct_smul ..)

theorem pairing_injective (n : ℕ) : Function.Injective (pairing n) := by
  intro v w h
  funext i
  simpa only [pairing,LinearMap.mk₂_apply,dotProduct_single_one] using
    DFunLike.congr_fun h (Pi.single i 1)

theorem swap (u v w : Vec n) :
    Segre.pair (pairing n) (operator u) v w = Segre.pair (pairing n) (operator u) w v := by
  change ![v ⬝ᵥ w,(u*v) ⬝ᵥ w] = ![w ⬝ᵥ v,(u*w) ⬝ᵥ v]
  have h : (u*v) ⬝ᵥ w = (u*w) ⬝ᵥ v := by
    exact Finset.sum_congr rfl fun i _ ↦ mul_right_comm (u i) (v i) (w i)
  rw [h,dotProduct_comm v w]

def pencil (u : Vec n) : Projection n 2 := lift (Segre.pair (pairing n) (operator u)) (swap u)

theorem tensor_eq (u v w : Vec n) :
    tensor (pencil u) v w = ![v ⬝ᵥ w,(u*v) ⬝ᵥ w] :=
  lift_mul (Segre.pair (pairing n) (operator u)) (swap u) v w

theorem axis_product (u : Vec n) (i j : Fin n) :
    tensor (pencil u) (Pi.single i 1) (Pi.single j 1) = if j = i then ![1,u i] else 0 := by
  rw [tensor_eq,dotProduct_single_one,dotProduct_single_one]
  by_cases h : j = i
  · subst j
    simp [Pi.single_apply]
  funext k
  fin_cases k <;> simp [Pi.single_apply,h]

theorem regular (u : Vec n) : Regular (tensor (pencil u)) first := by
  have he : member (tensor (pencil u)) first = pairing n := by
    refine LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
    rw [member_apply,tensor_eq]
    rfl
  rw [Regular,he]
  exact ⟨pairing_injective n,(injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp (pairing_injective n)⟩

theorem ratio_eq (u : Vec n) : op (regular u) = operator u := by
  refine LinearMap.ext fun v ↦ (regular u).ext fun w ↦ ?_
  rw [op,ratio_spec,tensor_eq,tensor_eq]
  rfl

end FiniteHilbert.Segre.Diagonal
