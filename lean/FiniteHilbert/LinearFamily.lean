import FiniteHilbert.PairedEvaluation
import FiniteHilbert.ColumnTests
import HilbertModality.DenseFiber

/-!
# Elimination for the images of a fixed family of linear maps

For each source point x the functions on T are the entries of the
matrices, the constant 1, and the coordinates of F(t)x. Their span
does not depend on x. Neither a topology nor coordinates on T are
required.
-/

noncomputable section
open HilbertModality Submodule MvPolynomial
namespace FiniteHilbert.Uniform

abbrev Maps (T I J : Type) := T → (I → ℂ) →ₗ[ℂ] (J → ℂ)

abbrev Index (I J : Type) := I × J ⊕ Option J

variable {T I J : Type} [Fintype I] [Fintype J] (F : Maps T I J)

def entries (ij : I × J) (t : T) := F t (Pi.basisFun ℂ I ij.1) ij.2

def values (x : I → ℂ) : Index I J → T → ℂ :=
  Sum.elim (entries F) (fun j ↦ j.elim 1 (fun j t ↦ F t x j))

def joined (x : I → ℂ) (y : J → ℂ) : Index I J → (T → ℂ) × ℂ :=
  Sum.elim (fun ij ↦ (entries F ij,0)) (padded (fun t ↦ F t x) y)

omit [Fintype J] in
theorem expands (x : I → ℂ) (j : J) :
    (fun t ↦ F t x j) = ∑ i : I, x i • entries F (i,j) := by
  funext t
  have he := congrArg (fun u ↦ F t u j) ((Pi.basisFun ℂ I).sum_repr x)
  simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.basisFun_repr,
    entries] using he.symm

omit [Fintype J] in
private theorem span_le_values (x y : I → ℂ) :
    span ℂ (Set.range (values F x)) ≤ span ℂ (Set.range (values F y)) := by
  rw [span_le,Set.range_subset_iff]
  rintro (ij|_|j)
  · exact subset_span (show entries F ij ∈ Set.range (values F y) from ⟨.inl ij,rfl⟩)
  · exact subset_span (show (1 : T → ℂ) ∈ Set.range (values F y) from ⟨.inr none,rfl⟩)
  change (fun t ↦ F t x j) ∈ span ℂ (Set.range (values F y))
  rw [expands]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (subset_span
    (show entries F (i,j) ∈ Set.range (values F y) from ⟨.inl (i,j),rfl⟩))

omit [Fintype J] in
theorem span_values (x y : I → ℂ) :
    span ℂ (Set.range (values F x)) = span ℂ (Set.range (values F y)) :=
  le_antisymm (span_le_values F x y) (span_le_values F y x)

omit [Fintype J] in
theorem values_poly (t : T) (i : Index I J) : PolyOn id (fun x ↦ values F x i t) := by
  rcases i with ij|_|j
  · exact PolyOn.const id _
  · exact PolyOn.const id _
  refine (PolyOn.sum (f := fun x i ↦ x i * entries F (i,j) t)
    fun i ↦ (PolyOn.coord id i).mul (PolyOn.const id _)).congr fun x ↦ ?_
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun (expands F x j).symm t

theorem project_joined (x : I → ℂ) (y : J → ℂ) :
    (LinearMap.fst ℂ (T → ℂ) ℂ) ∘ col (joined F x y) = col (values F x) := by
  let e := AlgHom.fst ℂ (T → ℂ) ℂ
  have hf (i : Index I J) : e (joined F x y i) = values F x i := by
    rcases i with _|_|_ <;> rfl
  funext a
  change e (col (joined F x y) a) = col (values F x) a
  simp only [col,map_prod,map_pow,hf]

theorem test_closure {x : I → ℂ} {G : Finset (Index I J → ℕ)}
    (hg : Generates (values F x) G) (y : J → ℂ) :
    Passes (joined F x y) G ↔ y ∈ zeroLocus (vanishingIdeal (Set.range (fun t ↦ F t x))) := by
  rw [hg.test_iff (LinearMap.fst ℂ (T → ℂ) ℂ) (project_joined F x y),closure_iff_disjoint]
  rfl

end FiniteHilbert.Uniform
