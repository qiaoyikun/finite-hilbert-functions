import FiniteHilbert.HankelPencil
import FiniteHilbert.RowPolynomial
import HilbertModality.PolyCoords

/-! A polynomial matrix with no denominators at a collision. -/
noncomputable section
open HilbertModality Module LinearMap Polynomial
namespace FiniteHilbert.Segre.Collision

open Deformation
variable {p : ℂ[X]} {n d : ℕ}
variable {ι : ℂ → Fin n} {L : Blocks ℂ}

theorem entry_map {R S : Type*} [CommRing R] [CommRing S] {p : R[X]}
    (hp : p.Monic) (f : R →+* S) (d e : ℕ) (i j : Fin d) :
    f (entry p d e i j) = entry (p.map f) d e i j := by
  rw [entry,← Polynomial.coeff_map,Polynomial.map_modByMonic _ hp,
    Polynomial.map_pow,Polynomial.map_X,entry]

theorem entry_poly (L : Blocks ℂ) (ι : ℂ → Fin n) (d e : ℕ) (i j : Fin d) :
    PolyOn id (fun v : Vec n ↦ entry (rowPoly L (v ∘ ι)) d e i j) := by
  let w : ℂ → MvPolynomial (Fin n) ℂ := MvPolynomial.X ∘ ι
  refine ⟨entry (rowPoly L w) d e i j,fun v ↦ ?_⟩
  rw [entry_map (row_monic L w),row_map]
  have he : MvPolynomial.eval (id v) ∘ w = v ∘ ι := by
    funext a
    simp [w]
  rw [he]

theorem hankel_poly (L : Blocks ℂ) (ι : ℂ → Fin n) (d e : ℕ) (x y : Vec d) :
    PolyOn id (fun v : Vec n ↦ hankel (rowPoly L (v ∘ ι)) d e x y) := by
  let B := Pi.basisFun ℂ (Fin d)
  rw [← B.sum_repr x,← B.sum_repr y]
  simp only [hankel,B,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    gram_eval,smul_eq_mul]
  exact PolyOn.sum fun i ↦ (PolyOn.const id _).mul
    (PolyOn.sum fun j ↦ (PolyOn.const id _).mul (entry_poly L ι d e j i))

end FiniteHilbert.Segre.Collision
