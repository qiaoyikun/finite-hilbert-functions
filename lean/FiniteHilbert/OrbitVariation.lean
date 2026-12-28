import FiniteHilbert.PolynomialVelocity
import FiniteHilbert.OrbitPrime

/-!
# Differentiating change of basis

Differentiate the transport identity before solving it for the varied
product. This avoids differentiating the entries of the adjugate.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.OrbitParam
open Tangent

abbrev Slots (d : ℕ) := Fin d × Fin d ⊕ Unit
abbrev Endom (d : ℕ) := Vec d →ₗ[ℂ] Vec d

variable {d : ℕ}

def matrixMap (x : Param d) : Endom d := Matrix.toLin' (mat x)

def coefficients (b : Law d) (i : LawIndex d) : Polys (Slots d) :=
  (product_poly b i).choose

theorem coefficients_spec (b : Law d) (x : Param d) (i : LawIndex d) :
    lawCoordinates (product b x) i = MvPolynomial.eval x (coefficients b i) :=
  (product_poly b i).choose_spec x

def multiplier (d : ℕ) : Polys (Slots d) := (scale_poly (d := d)).choose

theorem multiplier_spec (x : Param d) : scale x = MvPolynomial.eval x (multiplier d) :=
  scale_poly.choose_spec x

def scaleRate (x : Param d) : Param d →ₗ[ℂ] ℂ :=
  (direction_linear x (multiplier d)).choose

theorem scale_varies (x h : Param d) : Varies x h scale (scaleRate x h) :=
  ⟨multiplier d,multiplier_spec,((direction_linear _ _).choose_spec h).symm⟩

def vertical (d : ℕ) (c : ℂ) : Param d := Sum.elim (fun _ ↦ 0) (fun _ ↦ c)

theorem vertical_zero (c : ℂ) : matrixMap (vertical d c) = 0 := by
  have he : mat (vertical d c) = 0 := Matrix.ext fun _ _ ↦ rfl
  rw [matrixMap,he,map_zero]

theorem scale_vertical (x : Param d) (c : ℂ) :
    scaleRate x (vertical d c) = c * (mat x).det ^ 2 := by
  let U := fun t : Param d ↦ fun i : Fin d × Fin d ↦ t (.inl i)
  have hp : PolyOn U (fun t ↦ (mat t).det ^ 2) :=
    (PolyOn.det (M := mat) fun i j ↦ PolyOn.coord U (i,j)).pow 2
  have hs : Varies x (vertical d c) scalar c := Varies.coord (ι := Slots d) (.inr ())
  have hm : Varies x (vertical d c) (fun t ↦ (mat t).det ^ 2) 0 :=
    Varies.of_polyOn hp (fun j ↦ Varies.coord (ι := Slots d) (.inl j))
  have he := (scale_varies x (vertical d c)).unique (hs.mul hm)
  simpa only [mul_zero,zero_add] using he

theorem mat_varies (x h : Param d) (u : Vec d) (i : Fin d) :
    Varies x h (fun t ↦ matrixMap t u i) (matrixMap h u i) := by
  have hv (j : Fin d) : Varies x h (fun t ↦ mat t i j * u j) (mat h i j * u j) := by
    have hg : Varies x h (fun t ↦ mat t i j) (mat h i j) := Varies.coord (ι := Slots d) (.inl (i,j))
    simpa only [mul_zero,zero_add] using hg.mul (Varies.const (u j))
  exact Varies.sum (F := fun t j ↦ mat t i j * u j) (A := fun j ↦ mat h i j * u j) hv

def lawRate (b : Law d) (x h : Param d) : Law d :=
  lawOfCoordinates (differential (coefficients b) x h)

theorem law_varies (b : Law d) (x h : Param d) (i : LawIndex d) :
    Varies x h (fun t ↦ lawCoordinates (product b t) i) (lawCoordinates (lawRate b x h) i) := by
  rw [lawRate,lawCoordinates_lawOfCoordinates,differential_apply]
  exact ⟨_,fun t ↦ coefficients_spec b t i,rfl⟩

theorem rate_identity (b : Law d) (x h : Param d) (u v : Vec d) :
    lawRate b x h (matrixMap x u) (matrixMap x v) +
      product b x (matrixMap x u) (matrixMap h v) +
      product b x (matrixMap h u) (matrixMap x v) =
      scale x • matrixMap h (b u v) + scaleRate x h • matrixMap x (b u v) := by
  funext k
  have hl := Varies.law_apply (β := product b) (β' := lawRate b x h)
    (u := fun t ↦ matrixMap t u) (v := fun t ↦ matrixMap t v)
    (law_varies b x h) (mat_varies x h u) (mat_varies x h v) k
  have hr := (scale_varies x h).mul (mat_varies x h (b u v) k)
  exact (hl.congr (g := fun t ↦ scale t * matrixMap t (b u v) k)
    (fun t ↦ congrFun (product_matrix b t u v) k)).unique hr

end FiniteHilbert.OrbitParam
