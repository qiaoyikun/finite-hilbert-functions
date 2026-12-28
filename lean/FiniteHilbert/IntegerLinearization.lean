import FiniteHilbert.IntegerPencils
import FiniteHilbert.PencilLinearization

/-! Multiplying all product columns by a common nonzero scalar preserves the class. -/
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Four

theorem MatrixPair.of_squares {M : MatrixPair} {P : Projection 4 2}
    {x : Classes [1,4,2]} {d : ℂ} (h : law P ∈ orbit x) (hd : d ≠ 0)
    (he : ∀ v, ![(M.A.map Int.cast).form v v,(M.B.map Int.cast).form v v] =
      d • tensor P v v) : law M.realize ∈ orbit x := by
  let g := LinearEquiv.smulOfNeZero ℂ (Vec 2) d hd
  have hh : M.realize = pull P LinearMap.id g.toLinearMap := by
    apply squares_ext
    intro v
    change tensor (pencil _ _) v v = tensor (pull P LinearMap.id g.toLinearMap) v v
    rw [tensor_pull,tensor_pencil]
    exact he v
  rw [hh]
  exact lawOrbit_trans h (pull_invertible P (f := LinearMap.id) (g := g.toLinearMap)
    Function.bijective_id g.bijective)

def sparse (a b d : ℤ) : MatrixPair :=
  ⟨⟨-a,0,0,0,0,d,0,0,0,d⟩,⟨-4*b,0,d,0,-4*d,0,0,0,0,0⟩⟩

theorem sparse_orbit {a b : ℂ} {x : Classes [1,4,2]}
    (h : law (linearization a b) ∈ orbit x) {i j d : ℤ}
    (hd : (d : ℂ) ≠ 0) (hi : (i : ℂ) = d*a) (hj : (j : ℂ) = d*b) :
    law (sparse i j d).realize ∈ orbit x := by
  apply MatrixPair.of_squares h hd
  intro v
  rw [linearization,tensor_pencil]
  funext k
  fin_cases k <;> simp [sparse,Gram.form,Gram.map,linearA,linearB,hi,hj] <;> ring

end FiniteHilbert.Segre.Four
