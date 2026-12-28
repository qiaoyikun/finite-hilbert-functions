import FiniteHilbert.CommonSources
import FiniteHilbert.FieldVertices

/-! Exact sizes of simultaneous source sets over arbitrary
subfields. All isomorphisms and specializations remain complex. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}
open Presentation Parameters Descent
variable {H : HF} (D : Diagram H d) {x y : Classes H}
variable {k : Subfield ℂ} {S : Set (Classes H)}

theorem all_vertices :
    FieldVertices D ⊤ (Set.univ : Set (Classes H)) := by
  refine ⟨Set.subset_univ _,?_⟩
  apply Set.Subset.trans _ (fixed_algebraic ⊤ _)
  exact fun a _ ↦ top_unique (base_le_moduliField ⊤ a)

theorem profile_subset (ha : D.map u ∈ sources D J) :
    D.profileSet u ⊆ sources D J := by
  rintro _ ⟨v,hv,rfl⟩
  rw [map_mem,← hv.1,← hv.sizes_eq]
  exact (map_mem D).mp ha

theorem large (h : FieldVertices D k S) (hv : Labels d J)
    (hw : demand J ≤ d) (hs : 4 ≤ capacity d J) :
    Nonempty (↥(sources D J ∩ S) ≃ k) := by
  obtain ⟨u,he,hu⟩ := max_support D hv hw (by omega)
  obtain ⟨f,hf,hg⟩ := D.motion k (u := u) (by omega)
  exact card_of_parameters f (fun t ↦
    ⟨profile_subset D hu (hf t).2,h.split (hf t).1⟩) hg (fun _ ht ↦ h.algebraic ht.2)

theorem small (h : D.split k ⊆ S) (hv : Labels d J)
    (hw : demand J ≤ d) (hs : capacity d J = 3) :
    ∃ a ∈ D.split ⊥, sources D J ∩ S = {a} := by
  obtain ⟨u,hu,he⟩ := singleton D hv hw hs
  refine ⟨_,D.split_few ⊥ hu.le,?_⟩
  rw [he,Set.inter_eq_self_of_subset_left]
  exact Set.singleton_subset_iff.mpr (h (D.split_few k hu.le))

theorem size (h : FieldVertices D k S) (hv : Labels d J) :
    (sources D J ∩ S).encard =
      if demand J ≤ d ∧ 3 ≤ capacity d J then
        if capacity d J = 3 then 1 else ⊤
      else 0 := by
  split
  next h₁ =>
    split
    next he =>
      obtain ⟨a,_,ha⟩ := small D h.split hv h₁.1 he
      rw [ha,Set.encard_singleton]
    next he =>
      obtain ⟨j⟩ := large D h hv h₁.1 (by omega)
      exact (Set.infinite_coe_iff.mp (j.infinite_iff.mpr inferInstance)).encard_eq
  next h₁ =>
    have he := Set.not_nonempty_iff_eq_empty.mp (mt (nonempty D hv).mp h₁)
    simp [he]

theorem small_integral (hd : 2 ≤ d) (hv : Labels d J) (hw : demand J ≤ d)
    (hs : capacity d J = 3) :
    (∀ a ∈ sources (relationDiagram hd) J, HasForm ℤ a) ∧
    (∀ a ∈ sources (outputDiagram hd) J, HasForm ℤ a) := by
  let F := RingHom.fieldRange (algebraMap ℚ ℂ)
  constructor
  · obtain ⟨u,hu,he⟩ := singleton (relationDiagram hd) hv hw hs
    rw [he]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha,integral_iff_rational,fieldRange_iff ℚ]
    exact split_relations hd F ((relationDiagram hd).split_few F hu.le)
  obtain ⟨u,hu,he⟩ := singleton (outputDiagram hd) hv hw hs
  rw [he]
  intro a ha
  rw [Set.mem_singleton_iff.mp ha,integral_iff_rational,fieldRange_iff ℚ]
  exact split_outputs hd F ((outputDiagram hd).split_few F hu.le)

theorem size_full (hv : Labels d J) :
    (sources D J).encard =
      if demand J ≤ d ∧ 3 ≤ capacity d J then
        if capacity d J = 3 then 1 else ⊤
      else 0 := by
  simpa using size D (all_vertices D) hv

theorem large_full (hv : Labels d J) (hw : demand J ≤ d) (hs : 4 ≤ capacity d J) :
    Nonempty (↥(sources D J) ≃ ℂ) := by
  have h := large D (all_vertices D) hv hw hs
  rw [Set.inter_univ] at h
  exact h.map fun j ↦ j.trans (Equiv.Set.univ ℂ)

end FiniteHilbert.BinaryForms.Common
