import FiniteHilbert.TranscendenceLimit
import HilbertModality.LineFiber

/-!
# Constructible sets and their one-coordinate fibers

Stability under field automorphisms is all the descent data used by
the dimension argument. It passes to the loci of finite nonempty and
infinite fibers of a projection.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

variable {ι : Type} {k : Subfield ℂ} {B : Set ℂ}
  {S : Set (ι ⊕ Unit → ℂ)} {x : ι → ℂ} {z : ℂ}

/-- Invariance under field automorphisms fixing k and the parameters B. -/
def Stable (k : Subfield ℂ) (B : Set ℂ) (T : Set (ι → ℂ)) : Prop :=
  ∀ σ, Fixes k B σ → ∀ x ∈ T, σ ∘ x ∈ T

theorem Stable.iff {T : Set (ι → ℂ)} (h : Stable k B T) {σ : ℂ ≃+* ℂ}
    (hs : Fixes k B σ) : σ ∘ x ∈ T ↔ x ∈ T := by
  refine ⟨fun hx ↦ ?_,h σ hs x⟩
  have he : σ.symm ∘ σ ∘ x = x := funext fun _ ↦ σ.symm_apply_apply _
  exact he ▸ h σ.symm hs.symm _ hx

theorem Stable.line (h : Stable k B S) {σ : ℂ ≃+* ℂ} (hs : Fixes k B σ) :
    lineFiber S (σ ∘ x) = σ '' lineFiber S x := by
  ext t
  obtain ⟨s,rfl⟩ := σ.surjective t
  rw [Set.mem_image]
  simp only [σ.injective.eq_iff, exists_eq_right]
  change Line.join (σ ∘ x) (σ s) ∈ S ↔ Line.join x s ∈ S
  rw [show Line.join (σ ∘ x) (σ s) = σ ∘ Line.join x s by funext i; cases i <;> rfl]
  exact h.iff hs

def finiteBase (S : Set (ι ⊕ Unit → ℂ)) :=
  {x | (lineFiber S x).Nonempty ∧ (lineFiber S x).Finite}

def largeBase (S : Set (ι ⊕ Unit → ℂ)) := {x | (lineFiber S x).Infinite}

theorem Stable.finiteBase (h : Stable k B S) : Stable k B (finiteBase S) := by
  intro σ hs x hx
  change (lineFiber S _).Nonempty ∧ (lineFiber S _).Finite
  rw [h.line hs]
  exact ⟨hx.1.image _,hx.2.image _⟩

theorem Stable.largeBase (h : Stable k B S) : Stable k B (largeBase S) := by
  intro σ hs x hx
  change (lineFiber S _).Infinite
  rw [h.line hs]
  exact Set.Infinite.image σ.injective.injOn hx

theorem fiber_dichotomy [Fintype ι] (hs : ConstructibleSet S) (x : ι → ℂ) :
    (lineFiber S x).Finite ∨ (lineFiber S x)ᶜ.Finite := by
  apply hs.induction_on (P := fun T ↦ (lineFiber T x).Finite ∨ (lineFiber T x)ᶜ.Finite)
  · intro f
    obtain ⟨p,hp⟩ := Line.polynomial f
    by_cases h : Line.specialize p x = 0
    · right
      apply Set.finite_empty.subset
      intro y hy
      apply False.elim
      apply hy
      change MvPolynomial.eval (Line.join x y) f = 0
      rw [hp,h,Polynomial.eval_zero]
    left
    exact (Polynomial.finite_setOf_isRoot h).subset fun y hy ↦ by
      change MvPolynomial.eval (Line.join x y) f = 0 at hy
      rwa [hp] at hy
  · right
    simp [lineFiber]
  · rintro T U (ht|ht) hu
    · exact Or.inl (ht.inter_of_left (lineFiber U x))
    rcases hu with hu|hu
    · exact Or.inl (hu.inter_of_right (lineFiber T x))
    right
    exact (ht.union hu).subset fun y hy ↦ not_and_or.mp hy
  · rintro T U ht (hu|hu)
    · rcases ht with ht|ht
      · exact Or.inl (ht.union hu)
      exact Or.inr (ht.subset fun _ h h' ↦ h (Or.inl h'))
    exact Or.inr (hu.subset fun _ h h' ↦ h (Or.inr h'))
  · rintro T (ht|ht)
    · exact Or.inr (ht.subset fun _ h ↦ not_not.mp h)
    exact Or.inl ht

theorem finite_fiber_algebraic (h : Stable k B S)
    (hf : (lineFiber S x).Finite) (hz : z ∈ lineFiber S x) :
    z ∈ fieldOf k (B ∪ Set.range x) := by
  apply algebraic_of_finite hf
  intro σ hσ
  have he : σ ∘ x = x := funext fun i ↦ hσ.2 _ (Or.inr (Set.mem_range_self i))
  have hh := h.line (x := x) (hσ.mono Set.subset_union_left)
  rw [he] at hh
  exact hh.symm ▸ Set.mem_image_of_mem σ hz

variable [Fintype ι]

theorem large_fiber_new (hB : B.Finite) (hs : ConstructibleSet S) (hx : x ∈ largeBase S)
    (ha : Available k (trSize k (B ∪ Set.range x) + 1)) :
    ∃ z ∈ lineFiber S x, z ∉ fieldOf k (B ∪ Set.range x) := by
  obtain ⟨z,hz,h⟩ := ha.avoid (hB.union (Set.finite_range x))
    ((fiber_dichotomy hs x).resolve_left hx)
  exact ⟨z,not_not.mp hz,h⟩

theorem large_fiber_base (hs : ConstructibleSet S) (hx : x ∈ largeBase S) :
    ∃ z ∈ lineFiber S x, z ∈ k := by
  have hc := (fiber_dichotomy hs x).resolve_left hx
  have hk : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  obtain ⟨z,hz,he⟩ := hk.exists_notMem_finite hc
  exact ⟨z,not_not.mp he,hz⟩

end FiniteHilbert.Parameters
