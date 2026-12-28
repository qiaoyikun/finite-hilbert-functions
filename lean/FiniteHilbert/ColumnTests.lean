import FiniteHilbert.EliminationOrder

/-!
# Finite elimination tests for a quotient of two column families

Paired evaluation records a polynomial as a function on the image
together with its value at a proposed limit. Projection to the first
factor should be injective on the span of the output columns in
every degree. A finite list of marked columns suffices to test this.
-/

noncomputable section
open Submodule
namespace FiniteHilbert.Uniform

variable {κ ι : Type} [Fintype κ] [Fintype ι]
  {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]

theorem output_span (v : κ ⊕ ι → R) (n : ℕ) :
    span ℂ (col v '' outputs κ ι n) = span ℂ (Set.range (v ∘ Sum.inr)) ^ n := by
  rw [← col_span]
  congr 1
  ext x
  constructor
  · rintro ⟨a,⟨ha,hz⟩,rfl⟩
    have h := aux_eq_zero.mp hz
    refine ⟨a ∘ Sum.inr,?_,?_⟩
    · change weight a = n at ha
      rw [weight,Fintype.sum_sum_type,show ∑ i, a (.inl i) = 0 from hz,zero_add] at ha
      exact ha
    unfold col
    rw [Fintype.prod_sum_type (f := fun i : κ ⊕ ι ↦ v i ^ a i)]
    simp [h,Function.comp_def]
  rintro ⟨a,ha,rfl⟩
  refine ⟨Sum.elim (fun _ ↦ 0) a,⟨?_,aux_eq_zero.mpr (fun _ ↦ rfl)⟩,?_⟩
  · change weight a = n at ha
    change weight _ = n
    simpa [weight,Fintype.sum_sum_type] using ha
  unfold col
  rw [Fintype.prod_sum_type]
  simp [Function.comp_def]

variable {v : κ ⊕ ι → R} {w : κ ⊕ ι → A}
  {G : Finset (κ ⊕ ι → ℕ)}

def Passes (w : κ ⊕ ι → A) (G : Finset (κ ⊕ ι → ℕ)) :=
  ∀ g ∈ G, aux g = 0 → Marked w g

theorem Generates.test_iff (hg : Generates v G)
    (f : A →ₗ[ℂ] R) (hf : f ∘ col w = col v) :
    Passes w G ↔ ∀ n : ℕ,
      Disjoint (span ℂ (Set.range (w ∘ Sum.inr)) ^ n) (LinearMap.ker f) := by
  simp_rw [← output_span]
  constructor
  · intro hp n
    apply span_disjoint key_injective (outputs_finite _ _ _) _ f
    intro a ha
    rw [hf,Redundant,Redundant,before_outputs ha]
    exact hg.output hp ha.2
  intro hd g hG hz
  have gm : g ∈ outputs κ ι (weight g) := ⟨rfl,hz⟩
  have hs : before g ⊆ outputs κ ι (weight g) := by
    rw [← before_outputs gm]
    exact Set.sep_subset _ _
  have hm : f (col w g) ∈ map f (span ℂ (col w '' before g)) := by
    rw [map_span,Set.image_image,← Function.comp_def (f := f),hf]
    rw [← Function.comp_apply (f := f),hf]
    exact hg.1 g hG
  obtain ⟨z,hzm,he⟩ := Submodule.mem_map.mp hm
  have hzg : z = col w g :=
    LinearMap.injOn_of_disjoint_ker (Set.Subset.refl _) (hd _)
      (span_mono (Set.image_mono hs) hzm) (subset_span (Set.mem_image_of_mem _ gm)) he
  subst z
  exact hzm

end FiniteHilbert.Uniform
