import FiniteHilbert.IntegralTable
import FiniteHilbert.QuadraticLocus
import FiniteHilbert.Components

/-! # Recovering a cube-zero table from the images of quadratic monomials -/

open HilbertModality Module
namespace FiniteHilbert.SymSq
open IntegralTable

variable {n q : ℕ} {ι : Type}

def productZ (m : Fin n → Fin n → Entry ι) :
    Fin n ⊕ ι → Fin n ⊕ ι → Entry (Fin n ⊕ ι)
  | .inl i, .inl j => rename Sum.inr (m i j)
  | _, _ => []

def tableZ [FinEnum ι] (m : Fin n → Fin n → Entry ι) : IntegralTable := number (productZ m)

theorem eval_mem (V : ι → Vec q) (u : Entry ι) :
    eval V u ∈ Submodule.span ℂ (Set.range V) := by
  induction u with
  | nil => exact Submodule.zero_mem _
  | cons t u ih =>
    change (t.1 : ℂ) • V t.2 + eval V u ∈ _
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self t.2))) ih

theorem tableZ_correct [FinEnum ι] [Fintype ι] (m : Fin n → Fin n → Entry ι)
    (A : Projection n q) (hs : Function.Surjective A)
    {a : Classes [1,n,q]} (ha : law A ∈ orbit a) (V : ι → Vec q)
    (hc : Fintype.card ι = q)
    (h : ∀ i j, A (basis n s(i,j)) = eval V (m i j)) :
    (tableZ m).Represents a := by
  have ht : ⊤ ≤ Submodule.span ℂ (Set.range V) := by
    rw [← LinearMap.range_eq_top.mpr hs, ← Submodule.map_top, ← (basis n).span_eq,
      Submodule.map_span, ← Set.range_comp, Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    refine Sym2.inductionOn x fun i j ↦ ?_
    rw [Function.comp_apply, h]
    exact eval_mem _ _
  let C : Basis ι ℂ (Vec q) :=
    basisOfTopLeSpanOfCardEqFinrank V ht (by simpa [Vec] using hc)
  let B := ((Pi.basisFun ℂ (Fin n)).prod C).map (Quad.split n q).symm
  have h₁ (i : Fin n) : B (.inl i) = Quad.left n q (basisVector i) := by
    rw [bv]
    simp [B, Quad.left]
  have h₂ (j : ι) : B (.inr j) = Quad.right n q (V j) := by
    simp [B, Quad.right, C]
  let β : Locus [1,n,q] := ⟨law A, orbit_subset _ ha⟩
  rw [(eq_ofLaw_iff a β).mpr ha]
  apply number_represents _ β B
  intro i j
  change law A (B i) (B j) = _
  rw [law_apply]
  cases i <;> cases j <;>
    simp only [h₁, h₂, productZ, eval_nil, Quad.front_left, Quad.front_right, map_zero,
      LinearMap.zero_apply, mul_basis, h, map_eval, eval_rename]
  exact congrArg (fun f ↦ eval f _) (show Quad.right n q ∘ V = B ∘ Sum.inr from (funext h₂).symm)

end FiniteHilbert.SymSq
