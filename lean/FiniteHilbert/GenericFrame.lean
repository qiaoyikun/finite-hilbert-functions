import FiniteHilbert.FreeCoordinates
import HilbertModality.ExtraOrbit
import HilbertModality.AlgebraicSystem

/-!
# Independent entries in a frame

A basis of an r-dimensional subspace can be chosen so that a square
block of its ambient coordinates contributes r² parameters over any
prescribed finite set. This does not assume descent of the subspace.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters
namespace FiniteHilbert.Terminal.Flow

variable {k : Subfield ℂ} [Countable k] {B : Set ℂ}
variable {r : ℕ}

def squareMatrix (z : Fin r × Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i j ↦ z (i,j)

theorem independent_matrix (k : Subfield ℂ) [Countable k] (hB : B.Finite) (r : ℕ) :
    ∃ z : Fin r × Fin r → ℂ, (squareMatrix z).det ≠ 0 ∧
      trSize k (B ∪ Set.range z) = trSize k B + r^2 := by
  let U := {z : Fin r × Fin r → ℂ | (squareMatrix z).det ≠ 0}
  have hc : AlgebraicSet Uᶜ := by
    have hp : PolyOn id (fun z : Fin r × Fin r → ℂ ↦ (squareMatrix z).det) :=
      PolyOn.det fun i j ↦ PolyOn.coord id (i,j)
    simpa only [U,Set.compl_setOf,ne_eq,not_not] using
      algebraic_equation hp (PolyOn.const id 0)
  have hn : U.Nonempty := by
    refine ⟨fun p ↦ (1 : Matrix (Fin r) (Fin r) ℂ) p.1 p.2,?_⟩
    change (1 : Matrix (Fin r) (Fin r) ℂ).det ≠ 0
    rw [Matrix.det_one]
    exact one_ne_zero
  have hs : Stable k B U := by
    intro σ _ x hx
    change (σ.mapMatrix (squareMatrix x)).det ≠ 0
    rw [← σ.map_det]
    exact (map_ne_zero_iff σ σ.injective).mpr hx
  have hd := Quad.dim_of_algebraic_compl hc hn
  rw [Fintype.card_prod,Fintype.card_fin,← sq] at hd
  obtain ⟨z,hz,hr⟩ := (hs.spectrum hB (by simpa using hc.constructible.compl) _).mp hd.ge
  exact ⟨z,hz,by rw [← rankAt_add k hB,hr]⟩

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Fintype ι]

theorem independent_basis (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) (hr : finrank ℂ V = r) :
    ∃ (b : Basis (Fin r) ℂ V) (j : Fin r → ι),
      trSize k (B ∪ Set.range fun p : Fin r × Fin r ↦ f (b p.2) (j p.1)) =
        trSize k B + r^2 := by
  subst r
  let s := finrank ℂ V
  obtain ⟨j,e,he⟩ := Coordinates.projections f hf
  obtain ⟨z,hz,h⟩ := independent_matrix k hB s
  let g := Matrix.toLinearEquiv (Pi.basisFun ℂ (Fin s)) (squareMatrix z)
    (isUnit_iff_ne_zero.mpr hz)
  let b := (Pi.basisFun ℂ (Fin s)).map (g.trans e.symm)
  refine ⟨b,j,?_⟩
  have hb (i l : Fin s) : f (b l) (j i) = z (i,l) := by
    rw [← he]
    simp only [b,Basis.map_apply,LinearEquiv.trans_apply,
      g,Matrix.toLinearEquiv_apply,Matrix.toLin_eq_toLin',Matrix.toLin'_apply,
      Pi.basisFun_apply,Matrix.mulVec_single_one]
    exact congrFun (e.apply_symm_apply ((squareMatrix z).col l)) i
  exact (show (fun p : Fin s × Fin s ↦ f (b p.2) (j p.1)) = z from
    funext fun p ↦ hb p.1 p.2).symm ▸ h

theorem independent_vector (k : Subfield ℂ) [Countable k] (hB : B.Finite)
    (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    ∃ (v : V) (j : Fin (finrank ℂ V) → ι),
      trSize k (B ∪ Set.range fun i ↦ f v (j i)) =
        trSize k B + finrank ℂ V := by
  obtain ⟨j,e,he⟩ := Coordinates.projections f hf
  let s := finrank ℂ V
  have hs : Stable k B (Set.univ : Set (Vec s)) := fun _ _ _ _ ↦ trivial
  have hd : natDim s ≤ affineDim (Set.univ : Set (Vec s)) := by
    rw [Extra.univ_dim,Fintype.card_fin]
  obtain ⟨z,_,hr⟩ := (hs.spectrum hB constructible_univ s).mp hd
  refine ⟨e.symm z,j,?_⟩
  have h : (fun i ↦ f (e.symm z) (j i)) = z := by
    ext i
    rw [← he,e.apply_symm_apply]
  rw [h,← rankAt_add k hB,hr]

end FiniteHilbert.Terminal.Flow
