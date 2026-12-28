import FiniteHilbert.TernaryAdjugate

/-! A polynomial determinant on law coordinates sampling the span of the adjugate. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SingularPencil
open FiniteHilbert.SingularPencil.FourVariables Matrix
namespace FiniteHilbert.Segre.Four

open HilbertModality.Conics

variable {n : ℕ}

def rawBilinear (z : Law 6) (i j : Fin 4) :=
  Quad.back 4 2 (z (Quad.left 4 2 (basisVector i)) (Quad.left 4 2 (basisVector j)))

def member4 (z : Law 6) (a b : ℂ) : Mat :=
  Matrix.of fun i j ↦ a*rawBilinear z i j 0 + b*rawBilinear z i j 1

theorem raw_poly (i j : Fin 4) (k : Fin 2) :
    PolyOn lawCoordinates fun z ↦ rawBilinear z i j k := by
  let L : Law 6 →ₗ[ℂ] ℂ :=
    { toFun z := rawBilinear z i j k
      map_add' := by intros; simp [rawBilinear]
      map_smul' := by intros; simp [rawBilinear] }
  exact law_linear L

theorem member4_poly (i j : Fin 4) (a b : ℂ) :
    PolyOn lawCoordinates fun z ↦ member4 z a b i j :=
  ((PolyOn.const _ a).mul (raw_poly _ _ 0)).add ((PolyOn.const _ b).mul (raw_poly _ _ 1))

theorem cofactor_poly (i j : Fin 4) (a b : ℂ) :
    PolyOn lawCoordinates fun z ↦ (member4 z a b).adjugate i j := by
  simp only [adjugate_fin_succ_eq_det_submatrix]
  exact (PolyOn.const _ _).mul (PolyOn.det fun _ _ ↦ member4_poly _ _ a b)

def grid (uv : Fin n → Fin 4 × Fin 4) (ab : Fin n → ℂ × ℂ) (F : ℂ → ℂ → Mat) :=
  Matrix.of fun i j ↦ (F (ab j).1 (ab j).2).adjugate (uv i).1 (uv i).2

theorem grid_poly (uv : Fin n → Fin 4 × Fin 4) (ab : Fin n → ℂ × ℂ) :
    PolyOn lawCoordinates fun z ↦ (grid uv ab (member4 z)).det :=
  PolyOn.det fun _ _ ↦ cofactor_poly _ _ _ _

variable {A : Projection 4 2} {F : ℂ → ℂ → Mat}

theorem raw_law (A : Projection 4 2) (i j : Fin 4) :
    rawBilinear (law A) i j = tensor A (basisVector i) (basisVector j) := by
  rw [rawBilinear,law_tensor,Quad.front_left,Quad.front_left,Quad.back_right]

theorem Presents.read (h : Presents A F) : member4 (law A) = F := by
  funext a b
  apply Matrix.ext
  intro i j
  rw [member4,Matrix.of_apply,raw_law,h,basisVector,basisVector,single_dotProduct,
    mulVec,dotProduct_single,one_mul,mul_one]

theorem Presents.pull (h : Presents A F) (f : End ℂ (Vec 4)) (g : End ℂ (Vec 2)) (a b : ℂ) :
    let X := columns4 (fun i ↦ f (basisVector i))
    member4 (law (pull A f g)) a b =
      Xᵀ * F (combine g a b ![1,0]) (combine g a b ![0,1]) * X := by
  dsimp only
  apply Matrix.ext
  intro i j
  rw [member4,Matrix.of_apply,raw_law,tensor_pull,sandwich,← h]
  change combine g a b (tensor A _ _) = _
  rw [expand_pair]
  ring

end FiniteHilbert.Segre.Four
