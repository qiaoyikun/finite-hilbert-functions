import FiniteHilbert.IntegralForm
import FiniteHilbert.CountableForms
import Mathlib.SetTheory.Cardinal.Subfield

/-! # A common field of definition for a family of algebras -/

noncomputable section
open HilbertModality Module TensorProduct Cardinal
namespace FiniteHilbert.Descent

variable {H : HF}

section Basis

variable {ι : Type} [Fintype ι]
variable {A : Type} [CommRing A] [Algebra ℂ A] (B : Basis ι ℂ A)

/-- Coordinates of the unit and the multiplication tensor in one basis. -/
def coefficients : Set ℂ :=
  Set.range (fun i ↦ B.repr 1 i) ∪
  Set.range (fun t : ι × ι × ι ↦ B.repr (B t.1 * B t.2.1) t.2.2)

theorem coefficients_finite : (coefficients B).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

theorem descend_basis (K : Subfield ℂ) (h : coefficients B ⊆ K) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R),
      Nonempty (Basis ι K R) ∧ Nonempty (ℂ ⊗[K] R ≃ₐ[ℂ] A) := by
  letI : Algebra K A := Algebra.compHom A K.subtype
  letI : IsScalarTower K ℂ A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let P := Submodule.span K (Set.range B)
  have hm (x : A) (hx : ∀ i, B.repr x i ∈ K) : x ∈ P := by
    rw [← B.sum_repr x]
    refine P.sum_mem fun i _ ↦ ?_
    exact P.smul_mem (⟨_,hx i⟩ : K) (Submodule.subset_span (Set.mem_range_self i))
  have ho : (1 : A) ∈ P := hm _ fun i ↦ h (Or.inl ⟨i,rfl⟩)
  have hp : P * P ≤ P := by
    unfold P
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact hm _ fun k ↦ h (Or.inr ⟨(i,j,k),rfl⟩)
  let L := P.toSubalgebra ho (fun x y hx hy ↦ Submodule.mul_le.mp hp x hx y hy)
  let C : Basis ι K L := (B.restrictScalars K).map L.toSubmoduleEquiv
  have hc (i) : (C i).val = B i := B.restrictScalars_apply K i
  obtain ⟨f,_⟩ := SparseTable.complexification L C B hc
  exact ⟨L,inferInstance,inferInstance,⟨C⟩,⟨f⟩⟩

end Basis

def parameters (a : Classes H) : Set ℂ :=
  coefficients (Module.finBasis ℂ a.out.val.carrier)

theorem parameters_finite (a : Classes H) : (parameters a).Finite := coefficients_finite _

theorem hasForm_of_parameters {a : Classes H} {K : Subfield ℂ} (h : parameters a ⊆ K) :
    HasForm K a := by
  obtain ⟨R,_,_,B,hf⟩ := descend_basis (Module.finBasis ℂ a.out.val.carrier) K h
  exact ⟨R,inferInstance,inferInstance,_,B,hf⟩

theorem common_field {U : Set (Classes H)} (hf : U.Finite) (k : Subfield ℂ) [Countable k] :
    ∃ (S : Set ℂ) (K : Subfield ℂ), S.Finite ∧ K = Subfield.closure (↑k ∪ S) ∧
      k ≤ K ∧ Countable K ∧ ∀ a ∈ U, HasForm K a := by
  let S := ⋃ a ∈ U, parameters a
  have hs : S.Finite := hf.biUnion fun a _ ↦ parameters_finite a
  let K := Subfield.closure (↑k ∪ S)
  refine ⟨S,K,hs,rfl,fun x hx ↦ Subfield.subset_closure (Or.inl hx),?_,?_⟩
  · have hc := (Set.countable_coe_iff.mp (inferInstance : Countable k)).union hs.countable
    exact mk_le_aleph0_iff.mp ((Subfield.cardinalMk_closure_le_max _).trans
      (max_le (mk_le_aleph0_iff.mpr hc.to_subtype) le_rfl))
  intro a ha
  apply hasForm_of_parameters
  intro z hz
  exact Subfield.subset_closure (Or.inr (Set.subset_iUnion₂ a ha hz : z ∈ S))

end FiniteHilbert.Descent
