import FiniteHilbert.SelectGenerators
import FiniteHilbert.PolynomialLinear
import FiniteHilbert.ConjugateDegree

/-!
# Independent coordinates on an affine subspace

Some of the ambient coordinate projections restrict to affine coordinates.
This choice makes descent transparent even if the initial parametrization
uses transcendental coefficients.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Coordinates

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem projections [Fintype ι] (f : V →ₗ[ℂ] (ι → ℂ)) (hf : Function.Injective f) :
    ∃ (j : Fin (finrank ℂ V) → ι) (e : V ≃ₗ[ℂ] Vec (finrank ℂ V)),
      ∀ x i, e x i = f x (j i) := by
  classical
  let B := (Pi.basisFun ℂ ι).dualBasis
  have hs : Submodule.span ℂ (Set.range (f.dualMap ∘ B)) = ⊤ := by
    rw [Set.range_comp,← Submodule.map_span,B.span_eq,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (LinearMap.dualMap_surjective_of_injective hf)
  obtain ⟨j,b,hb⟩ := Presentation.select_basis (f.dualMap ∘ B) hs
    (finBasis ℂ V).toDualEquiv.finrank_eq.symm
  refine ⟨j,(evalEquiv ℂ V).trans b.dualBasis.equivFun,fun x i ↦ ?_⟩
  rw [LinearEquiv.trans_apply,Basis.dualBasis_equivFun,hb]
  change B (j i) (f x) = _
  simp only [B,Basis.coe_dualBasis,Basis.coord_apply,Pi.basisFun_repr]

/-- A global polynomial graph over a selection of ambient coordinates. -/
structure Graph (S : Set (ι → ℂ)) (d : ℕ) where
  j : Fin d → ι
  sectionMap : Vec d → ι → ℂ
  mem (y) : sectionMap y ∈ S
  project (y) : sectionMap y ∘ j = y
  recover {z} : z ∈ S → sectionMap (z ∘ j) = z
  poly (i) : PolyOn id (fun y ↦ sectionMap y i)

theorem affine_graph [Fintype ι] {S : Set (ι → ℂ)} (a : ι → ℂ) (f : V →ₗ[ℂ] (ι → ℂ))
    (hf : Function.Injective f) (hs : S = Set.range (fun x ↦ a - f x)) :
    Nonempty (Graph S (finrank ℂ V)) := by
  classical
  obtain ⟨j,e,he⟩ := projections f hf
  let x (y : Vec (finrank ℂ V)) := e.symm (a ∘ j - y)
  have h (v) : (a - f v) ∘ j = a ∘ j - e v := by
    ext i
    simp only [Function.comp_apply,Pi.sub_apply,he]
  refine ⟨⟨j,fun y ↦ a - f (x y),?_,?_,?_,?_⟩⟩
  · intro y
    rw [hs]
    exact Set.mem_range_self (x y)
  · intro y
    rw [h]
    simp [x]
  · rw [hs]
    rintro _ ⟨v,rfl⟩
    simp only [x,h,sub_sub_cancel,LinearEquiv.symm_apply_apply]
  · intro i
    let L := (LinearMap.proj i).comp (f.comp e.symm.toLinearMap)
    have hp (i) : PolyOn id (fun y : Vec (finrank ℂ V) ↦ (a ∘ j - y) i) :=
      (PolyOn.const id (a (j i))).sub (PolyOn.coord id i)
    exact (PolyOn.const id (a i)).sub (polynomial_linear (y := fun y ↦ a ∘ j - y) hp L)

variable {S : Set (ι → ℂ)} {d : ℕ} (g : Graph S d)

theorem Graph.equivariant (σ : ℂ ≃+* ℂ) (hs : ∀ z ∈ S, σ ∘ z ∈ S) (y : Vec d) :
    σ ∘ g.sectionMap y = g.sectionMap (σ ∘ y) := by
  have he := g.recover (hs _ (g.mem y))
  rw [Function.comp_assoc,g.project] at he
  exact he.symm

theorem Graph.over (k : Subfield ℂ) (hs : ∀ σ : ℂ ≃+* ℂ, ∀ z ∈ S, σ ∘ z ∈ S)
    (y : Fin d → k) : Set.range (g.sectionMap (fun i ↦ (y i : ℂ))) ⊆ k := by
  rintro _ ⟨i,rfl⟩
  apply Parameters.fixed_iff_mem.mp
  intro σ hσ
  have he := g.equivariant σ (hs σ) (fun j ↦ (y j : ℂ))
  rw [show σ ∘ (fun j ↦ (y j : ℂ)) = (fun j ↦ (y j : ℂ)) from
        funext fun j ↦ hσ.1 _ (y j).property] at he
  exact congrFun he i

end FiniteHilbert.Coordinates
