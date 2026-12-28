import FiniteHilbert.ImaginaryQuadratic
import FiniteHilbert.MarkDegree

/-! Divisors in k(i) on which corrected conjugation moves every point. Their
field of moduli is k, and every marked orbit has two elements
when the stabilizer acts trivially. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}
variable {ι κ : Type}
open Complex
def FreeCorrection (u : Vec d) : Prop :=
  ∃ π : Equiv.Perm (Fin d), u ∘ π ∈ images (conjugation ∘ u) ∧ ∀ i, u (π i) ≠ u i

theorem Antipodal.free (ha : Antipodal conjugation u) : FreeCorrection u := by
  obtain ⟨π,hπ⟩ := ha
  exact ⟨π,inversion hπ,fun i he ↦ conjugation_excludes _ (he ▸ hπ i)⟩

variable (hk : k ≤ realBase) (hc : Set.range u ⊆ withI k)
    (ha : FreeCorrection u)

theorem coordinates_models (hd : 2 ≤ d) (h : Set.range u ⊆ (k : Set ℂ)) :
    HasForm k ((relationDiagram hd).map u) ∧ HasForm k ((outputDiagram hd).map u) := by
  have he : coefficientField k u = k := by
    refine le_antisymm ?_ (base_le_coefficientField _ _)
    intro z hz
    apply fixed_iff_mem.mp
    intro σ hσ
    exact (fixes_coefficientField.mpr ⟨hσ,Equiv.refl _,
      funext fun i ↦ hσ.1 _ (h (Set.mem_range_self i))⟩).1 z hz
  have hf := coefficientField_forms hd k u
  rwa [he] at hf

include hk hc

theorem two_actions (hs : Fixes k ∅ σ) : σ ∘ u = u ∨ σ ∘ u = conjugation ∘ u := by
  rcases acts_on_withI hk hs with h|h
  · exact Or.inl (funext fun i ↦ h _ (hc (Set.mem_range_self i)))
  exact Or.inr (funext fun i ↦ h _ (hc (Set.mem_range_self i)))

include ha

theorem paired_moduli (hd : 2 ≤ d) :
    moduliField k ((relationDiagram hd).map u) = k := by
  refine le_antisymm ?_ (base_le_moduliField _ _)
  intro z hz
  apply fixed_iff_mem.mp
  intro σ hσ
  apply mem_moduliField.mp hz σ hσ
  rw [Marked.twist]
  rcases two_actions hk hc hσ with h|h
  · rw [h]
  rw [h,(relationDiagram hd).same]
  obtain ⟨π,hπ,_⟩ := ha
  exact ⟨π,hπ⟩

theorem two_marks (ht : TrivialSymmetry u) (i : Fin d) :
    (conjugates k (Marked.vector u i)).ncard = 2 := by
  have he : conjugates k (Marked.vector u i) =
      {Marked.vector u i,conjugation ∘ Marked.vector u i} := by
    ext z
    rw [Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ,hs,rfl⟩
      rw [← Marked.vector_map,← Marked.vector_map]
      rcases two_actions hk hc hs with h|h
      · exact Or.inl (congrArg (fun w ↦ Marked.vector w i) h)
      exact Or.inr (congrArg (fun w ↦ Marked.vector w i) h)
    rintro (rfl|rfl)
    · exact mem_conjugates _ _
    exact ⟨_,fixes_real_subfield hk,rfl⟩
  rw [he]
  apply Set.ncard_pair
  intro h
  obtain ⟨π,hm,hπ⟩ := ha
  rw [← Marked.vector_map,Marked.vector_match π hm] at h
  obtain ⟨ρ,hρ,hi⟩ := Marked.same_vector.mp h
  have hu : u (π i) = u i := hi ▸ congrFun (ht ρ hρ) i
  exact hπ i hu

open Moments

theorem paired_factors (hd : 2 ≤ d) (ht : TrivialSymmetry u)
    {t : ℕ} (hs : Separates u t) (i : Fin d) : (minpoly k (sample u t i)).natDegree = 2 :=
  (marked_degree hs (paired_moduli hk hc ha hd).le i).trans (two_marks hk hc ha ht i)

end FiniteHilbert.BinaryForms.Ordered
