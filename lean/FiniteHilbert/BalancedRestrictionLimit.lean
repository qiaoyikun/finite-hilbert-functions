import FiniteHilbert.BalancedAffineLimits

/-! Move the recovered subspace by an arbitrary linear embedding preserving its restricted pair. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}

theorem extend_embedding {I : Submodule ℂ U} [FiniteDimensional ℂ U]
    {a : I →ₗ[ℂ] U} (ha : Function.Injective a) :
    ∃ e : U ≃ₗ[ℂ] U, ∀ x : I, e x.val = a x := by
  let z : U →ₗ[ℂ] Vec 0 := 0
  have hz : Function.Surjective z := fun _ ↦ ⟨0,Subsingleton.elim _ _⟩
  obtain ⟨g,hg⟩ := LinearLift.extend rfl hz hz ha (fun _ ↦ Subsingleton.elim _ _)
  exact ⟨g,hg.agrees⟩

theorem input_limit (h : Congruent (tensor Z) (tensor A)) : SymSq.Fixed.Limit A Z := by
  obtain ⟨e,he⟩ := h
  exact subset_lawClosure _ (SymSq.Fixed.of_congruent e he)

theorem balanced_embedding (h : Compression.Decomposition A L H) (hl : BalancedAt L k)
    {a : recoveredSpace A →ₗ[ℂ] Vec n} (ha : Function.Injective a)
    (he : ∀ x y, tensor Z (a x) (a y) = tensor A x.val y.val) : SymSq.Fixed.Limit A Z := by
  obtain ⟨g,hg⟩ := extend_embedding ha
  let B := pull Z g.toLinearMap LinearMap.id
  have hc : Congruent (tensor B) (tensor Z) :=
    ⟨g,fun x y ↦ tensor_pull Z _ _ x y⟩
  refine (balanced_limit (Z := B) h hl ?_).trans (input_limit hc.symm)
  intro x hx y hy
  rw [show tensor B x y = tensor Z (g x) (g y) from tensor_pull _ _ _ _ _,
    hg ⟨x,hx⟩,hg ⟨y,hy⟩]
  exact he _ _

end FiniteHilbert.Segre.Kronecker
