import FiniteHilbert.SparseTable
import FiniteHilbert.RadicalFrame
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Finite free integral forms by adjoining the unit

The span over the integers of the unit and the displayed radical basis
is closed under multiplication. The canonical map from its complexification
is an algebra isomorphism because it takes a basis to a basis.
-/

noncomputable section
open HilbertModality Module TensorProduct
namespace FiniteHilbert.SparseTable

abbrev Index (S : SparseTable) := Unit ⊕ Fin S.rank

variable {S : SparseTable} {H : HF} {a : Classes H}

/-- Products, with integral scalar action, in a basis that includes the unit. -/
def Products (S : SparseTable) {R : Type} [CommRing R] (b : S.Index → R) : Prop :=
  b (.inl ()) = 1 ∧
    ∀ i j, b (.inr i) * b (.inr j) = ∑ k, S.read i j k • b (.inr k)

theorem Represents.unital_basis (h : S.Represents a) :
    ∃ B : Basis S.Index ℂ a.out.val.carrier, S.Products B ∧
      ∀ i : Fin S.rank, B (.inr i) ∈ maximal a.out.val := by
  obtain ⟨B,hB⟩ := (show S.decode.Represents a from h)
  let F := (RadicalFrame.nonempty (rep_models a)).some
  let U := ((Basis.singleton Unit ℂ).prod B).map F.split
  have h₁ : U (.inl ()) = 1 := by
    simp only [U, Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.inl_apply, Basis.singleton_apply]
    change algebraMap ℂ a.out.val.carrier 1 + F.f 0 = _
    rw [map_one, map_zero, add_zero]
  have h₂ (i : Fin S.rank) : U (.inr i) = F.f (B i) := by
    simp only [U, Basis.map_apply, Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.inr_apply]
    change algebraMap ℂ a.out.val.carrier 0 + F.f (B i) = _
    rw [map_zero, zero_add]
  refine ⟨U, ⟨h₁, fun i j ↦ ?_⟩, fun i ↦ (F.mem _).mp ⟨B i,(h₂ i).symm⟩⟩
  change U (.inr i) * U (.inr j) = ∑ k, S.read i j k • U (.inr k)
  rw [h₂, h₂, ← F.mul, hB, eval_decode, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Int.cast_smul_eq_zsmul, h₂]

section Algebra
variable {R : Type} [CommRing R]

theorem Products.closed {b : S.Index → R} (h : S.Products b) :
    let L := Submodule.span ℤ (Set.range b)
    L * L ≤ L := by
  dsimp only
  rw [Submodule.span_mul_span, Submodule.span_le]
  have hb (i : S.Index) : b i ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.subset_span (Set.mem_range_self i)
  rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  change b i * b j ∈ Submodule.span ℤ (Set.range b)
  rcases i with ⟨⟩|i
  · rw [h.1, one_mul]
    exact hb j
  rcases j with ⟨⟩|j
  · rw [h.1, mul_one]
    exact hb _
  rw [h.2 i j]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hb _)

variable [Algebra ℂ R]

/-- The integral span is the underlying module of a unital subalgebra. -/
theorem Products.order {B : Basis S.Index ℂ R} (h : S.Products B) :
    ∃ (L : Subalgebra ℤ R) (C : Basis S.Index ℤ L),
      (∀ i, (C i).val = B i) ∧ S.Products C := by
  let P := Submodule.span ℤ (Set.range B)
  have h₁ : (1 : R) ∈ P := h.1 ▸ (show B (.inl ()) ∈ P from
    Submodule.subset_span (Set.mem_range_self _))
  let L := P.toSubalgebra h₁ (fun x y hx hy ↦ Submodule.mul_le.mp h.closed x hx y hy)
  let C : Basis S.Index ℤ L := (B.restrictScalars ℤ).map L.toSubmoduleEquiv
  have hc (i) : (C i).val = B i := (B.restrictScalars_apply ℤ i)
  refine ⟨L,C,hc,Subtype.ext ((hc _).trans h.1),fun i j ↦ ?_⟩
  apply (show Function.Injective L.val from Subtype.val_injective)
  rw [map_mul, map_sum]
  simpa only [map_zsmul, Subalgebra.val_apply, hc] using h.2 i j

theorem complexification {ι K : Type} [CommRing K] [Algebra K ℂ] [Algebra K R]
    [IsScalarTower K ℂ R] (L : Subalgebra K R)
    (C : Basis ι K L) (B : Basis ι ℂ R) (hc : ∀ i, (C i).val = B i) :
    ∃ f : ℂ ⊗[K] L ≃ₐ[ℂ] R, ∀ c x, f (c ⊗ₜ[K] x) = c • (x : R) := by
  let f : ℂ ⊗[K] L →ₐ[ℂ] R := Algebra.TensorProduct.productLeftAlgHom
    (Algebra.ofId ℂ R) L.val
  have hf (c : ℂ) (x : L) : f (c ⊗ₜ[K] x) = c • (x : R) := by
    rw [Algebra.smul_def]
    rfl
  let D := C.baseChange ℂ
  have he : f.toLinearMap = (D.equiv B (Equiv.refl _)).toLinearMap := by
    apply D.ext
    intro i
    change f (D i) = D.equiv B (Equiv.refl _) (D i)
    rw [Basis.equiv_apply, Equiv.refl_apply]
    simp only [D, Basis.baseChange_apply, hf, one_smul, hc]
  have hbij : Function.Bijective f := by
    change Function.Bijective f.toLinearMap
    rw [he]
    exact (D.equiv B (Equiv.refl _)).bijective
  exact ⟨AlgEquiv.ofBijective f hbij, hf⟩

end Algebra

theorem Represents.integral_form (h : S.Represents a) :
    ∃ (L : Subalgebra ℤ a.out.val.carrier) (C : Basis S.Index ℤ L),
      S.Products C ∧ (∀ i, (C (.inr i)).val ∈ maximal a.out.val) ∧
      ∃ f : ℂ ⊗[ℤ] L ≃ₐ[ℂ] a.out.val.carrier,
        ∀ c x, f (c ⊗ₜ[ℤ] x) = c • (x : a.out.val.carrier) := by
  obtain ⟨B,hB,hm⟩ := h.unital_basis
  obtain ⟨L,C,hc,hC⟩ := hB.order
  exact ⟨L,C,hC,fun i ↦ by rw [hc]; exact hm _,complexification L C B hc⟩

end FiniteHilbert.SparseTable
