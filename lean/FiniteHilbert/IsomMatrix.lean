import FiniteHilbert.Orbit
import HilbertModality.QuadraticRank

/-!
# Matrix coordinates for isomorphisms of bilinear products

The change of coordinates is an ordinary invertible matrix. We do
not impose associativity, commutativity, or an identity element.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.LawIsom

variable {d : ℕ}

abbrev Coeff (d : ℕ) := Fin d × Fin d
abbrev Entries (d : ℕ) := Coeff d → ℂ

def mat (x : Entries d) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j ↦ x (i,j)

def lin (x : Entries d) : Vec d →ₗ[ℂ] Vec d := Matrix.toLin' (mat x)

def coords (T : Vec d →ₗ[ℂ] Vec d) : Entries d := fun p ↦ LinearMap.toMatrix' T p.1 p.2

@[simp] theorem lin_coords (T : Vec d →ₗ[ℂ] Vec d) : lin (coords T) = T :=
  Matrix.toLin'_toMatrix' T

@[simp] theorem coords_lin (x : Entries d) : coords (lin x) = x := by
  funext p
  simp only [coords,lin,LinearMap.toMatrix'_toLin']
  rfl

theorem lin_injective : Function.Injective (lin (d := d)) :=
  Function.LeftInverse.injective coords_lin

def gl (d : ℕ) : Set (Entries d) := {x | Function.Bijective (lin x)}

theorem mem_gl (x : Entries d) : x ∈ gl d ↔ (mat x).det ≠ 0 := by
  have he : Function.Bijective (lin x) ↔ Function.Injective (lin x) :=
    ⟨And.left,fun h ↦ ⟨h,LinearMap.injective_iff_surjective.mp h⟩⟩
  change Function.Bijective (lin x) ↔ _
  rw [he]
  change Function.Injective (mat x).mulVec ↔ _
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

def equiv {x : Entries d} (h : x ∈ gl d) : Vec d ≃ₗ[ℂ] Vec d :=
  LinearEquiv.ofBijective (lin x) h

theorem coords_gl (q : Vec d ≃ₗ[ℂ] Vec d) : coords q.toLinearMap ∈ gl d := by
  change Function.Bijective (lin _)
  rw [lin_coords]
  exact q.bijective

theorem gl_nonempty (d : ℕ) : (gl d).Nonempty :=
  ⟨_,coords_gl (LinearEquiv.refl _ _)⟩

theorem algebraic_singular (d : ℕ) : AlgebraicSet (gl d)ᶜ := by
  have h : (gl d)ᶜ = {x : Entries d | (mat x).det = 0} := by
    ext x
    simp [mem_gl]
  rw [h]
  exact algebraic_equation (PolyOn.det (M := mat) (fun i j ↦ PolyOn.coord id (i,j)))
    (PolyOn.const id 0)

theorem gl_dim (d : ℕ) : affineDim (gl d) = natDim (d^2) := by
  rw [Quad.dim_of_algebraic_compl (algebraic_singular d) (gl_nonempty d)]
  simp [Coeff,sq]

theorem lin_poly {Ω ι : Type} {r : Ω → ι → ℂ} {x : Ω → Entries d}
    (hx : ∀ i, PolyOn r (fun t ↦ x t i)) (u : Vec d) (k : Fin d) :
    PolyOn r (fun t ↦ lin (x t) u k) :=
  PolyOn.sum (f := fun t i ↦ x t (k,i)*u i) fun i ↦
    (hx (k,i)).mul (PolyOn.const _ (u i))

end FiniteHilbert.LawIsom
