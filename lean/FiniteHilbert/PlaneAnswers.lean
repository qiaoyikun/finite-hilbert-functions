import FiniteHilbert.PlaneNeighbours
import FiniteHilbert.PlaneModel

/-! Both profiles and all their incoming and outgoing arrows. -/
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic.Input

open Moduli Calculator
open scoped ENat

namespace Label

def size : Option ℕ → ℕ∞
  | some n => n
  | none => ⊤

variable {H : HF} (P : Panel H) (l : Label)

def dims (l : Label) (H : HF) := dimensionData H l.presentation

theorem dims_correct : l.dims H = dimensionsOf (P.labels l.vertex) := by
  apply dimensionData_spec
  rw [P.dim,rank_vertex]

theorem targets_correct (a : Classes H) :
    Arrow (P.labels l.vertex) a ↔ ∃ m ∈ l.targets, a = P.labels m.vertex := by
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  rw [P.covers,← target_iff]
  simp [eq_comm]

theorem sources_correct (a : Classes H) :
    Arrow a (P.labels l.vertex) ↔
    l.sources.elim (∃ t, a = P.labels (.regular t))
      (fun s ↦ ∃ m ∈ s, a = P.labels m.vertex) := by
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  rw [P.covers,← source_iff]
  cases l.sources <;> simp [eq_comm]

theorem list_count (s : List Label) (h : s.Nodup) :
    {a | ∃ m ∈ s, a = P.labels m.vertex}.encard = (s.length : ℕ∞) := by
  have he : {a | ∃ m ∈ s, a = P.labels m.vertex} =
      (P.labels ∘ vertex) '' (s.toFinset : Set Label) := by ext; simp [eq_comm]
  rw [he,(P.labels.injective.comp injective).injOn.encard_image,
    Set.encard_coe_eq_coe_finsetCard,List.toFinset_card_of_nodup h]

theorem counts_correct :
    valencies (P.labels l.vertex) = (size l.incoming,(l.targets.length : ℕ∞)) := by
  simp only [valencies,sources_correct P l,targets_correct P l,incoming]
  refine Prod.ext ?_ (list_count P _ l.distinct_targets)
  cases h : l.sources with
  | some s => exact list_count P s (l.distinct_sources h)
  | none =>
    let f := fun x : ℂ ↦ P.labels (.regular (some x))
    have hf : Function.Injective f := by intro x y hxy; simpa [f] using hxy
    have hi : Set.Infinite {a | ∃ t, a = P.labels (.regular t)} := by
      apply (Set.infinite_range_of_injective hf).mono
      rintro _ ⟨x,rfl⟩
      exact ⟨some x,rfl⟩
    exact hi.encard_eq

end Label

end FiniteHilbert.TernaryCubic.Input
