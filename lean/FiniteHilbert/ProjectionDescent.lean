import FiniteHilbert.ConjugateProjection
import FiniteHilbert.RadicalCoordinates

/-! A fixed system of quadratic products gives a table over the fixed field. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.SymSq

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {n q : ℕ} (σ : ℂ ≃+* ℂ)

def productBasis (n q : ℕ) : Basis (Fin (n+q)) ℂ (Vec (n+q)) :=
  ((((Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin q))).map
    (Quad.split n q).symm).reindex finSumFinEquiv)

theorem twistSplit_left (x : Vec n) :
    twistSplit σ n q (Quad.left n q x) = Quad.left n q (twist σ _ x) := by
  simp only [twistSplit,LinearEquiv.trans_apply,Quad.left,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearMap.inl_apply,LinearEquiv.apply_symm_apply]
  change (Quad.split n q).symm (twist σ _ x,twist σ _ 0) = _
  rw [map_zero]

theorem twist_productBasis (i : Fin (n+q)) :
    twistSplit σ n q (productBasis n q i) = productBasis n q i := by
  rw [productBasis,Basis.reindex_apply]
  cases finSumFinEquiv.symm i with
  | inl j =>
    have he : ((Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin q))).map
        (Quad.split n q).symm (.inl j) = Quad.left n q (basisVector j) := by
      simp [Quad.left,basisVector]
    rw [he,twistSplit_left,twist_basis]
  | inr j =>
    have he : ((Pi.basisFun ℂ (Fin n)).prod (Pi.basisFun ℂ (Fin q))).map
        (Quad.split n q).symm (.inr j) = Quad.right n q (basisVector j) := by
      simp [Quad.right,basisVector]
    rw [he,twistSplit_right,twist_basis]

theorem invariant_entry (x : Vec (n+q)) (h : twistSplit σ n q x = x) (i : Fin (n+q)) :
    σ ((productBasis n q).repr x i) = (productBasis n q).repr x i := by
  let B := productBasis n q
  let c := fun j ↦ σ (B.repr x j)
  have he : ∑ j, c j • B j = x := by
    calc
      _ = twistSplit σ n q (∑ j, B.repr x j • B j) := by
        simp only [map_sum,LinearEquiv.map_smulₛₗ,B,twist_productBasis]
        rfl
      _ = _ := by rw [B.sum_repr,h]
  exact (congrFun (B.repr_sum_self c) i).symm.trans (congrArg (fun y ↦ B.repr y i) he)

theorem form_of_projection {A : Projection n q} {a : Classes [1,n,q]}
    {k : Subfield ℂ} (ha : law A ∈ orbit a)
    (hf : ∀ σ, Fixes k ∅ σ → twistProjection σ A = A) : HasForm k a := by
  let B := productBasis n q
  apply form_iff_radical_table.mpr
  rw [tablesOf_eq]
  refine ⟨_,⟨_,lawOrbit_trans ha (transport_mem B.equivFun _),rfl⟩,?_⟩
  rintro _ ⟨⟨i,j,l⟩,rfl⟩
  rw [transported_coord]
  apply fixed_iff_mem.mp
  intro σ hσ
  apply invariant_entry
  change twistSplit σ n q (law A (productBasis n q i) (productBasis n q j)) = _
  rw [twistSplit_mul,hf σ hσ,twist_productBasis,twist_productBasis]
  rfl

end FiniteHilbert.SymSq
