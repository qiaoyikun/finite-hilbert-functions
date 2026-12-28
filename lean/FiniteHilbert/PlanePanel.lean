import FiniteHilbert.PlaneCommon
import FiniteHilbert.SharpSample

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Presentation FiniteHilbert.Terminal
open HilbertModality.Conics (V coords)
namespace FiniteHilbert.TernaryCubic

open Vertex
variable {u v w : Vertex}

open CofiniteDiagram
open BinaryForms (subdiagram)

structure Panel (H : HF) where
  labels : Vertex ≃o Classes H
  ambient : embDim H = 3
  size : ℕ
  terminal : Shape H size
  one : size * lastSize H = embDim H ^ 2
  dim (v : Vertex) : fiberDimension (labels v) = rank v

def relationsPanel : Panel relH := ⟨diagram,rfl,1,relShape,rfl,dimensions⟩
def outputsPanel : Panel outH := ⟨dualDiagram,rfl,9,polarPair.right,rfl,output_dimensions⟩

variable {H : HF} (P : Panel H) {S : Set (Classes H)}

theorem Panel.typical_iff (v : Vertex) :
    P.labels v ∈ typical (Classes H) ↔ Smooth v.form :=
  (typical_map P.labels _).trans (typical_iff_smooth v)

theorem Panel.eight : (Shape.regular H)ᶜ = P.labels '' (singularSet : Set Vertex) := by
  ext a
  obtain ⟨v,rfl⟩ := P.labels.surjective a
  have h : P.labels v ∈ typical (Classes H) → P.labels v ∈ topLevel H := by
    intro hv
    obtain ⟨t,rfl,_⟩ := (smooth_iff v).mp ((P.typical_iff v).mp hv)
    apply (le_maxFiber _).antisymm
    rw [P.dim]
    have hmax := P.terminal.maximum_le.trans (min_le_right _ _)
    rw [P.ambient] at hmax
    exact hmax
  rw [Set.mem_compl_iff,Shape.regular,Set.mem_inter_iff,and_iff_left_of_imp h]
  simp [P.typical_iff,mem_singularSet]

theorem Panel.count (P : Panel H) : (Shape.regular H)ᶜ.ncard = 8 := by
  rw [P.eight,Set.ncard_image_of_injective _ P.labels.injective]
  simpa using singularSet_card

theorem Panel.elementary_iff :
    (subdiagram S).IsElementary ↔ S.Infinite ∧ P.labels '' (singularSet : Set Vertex) ⊆ S := by
  rw [P.terminal.elementary_iff P.one,P.eight]

theorem Panel.named_test {α : Type*} [Finite α] (t : α → subdiagram S)
    (hs : S.Finite) (ht : Set.range (Subtype.val ∘ t) = P.labels '' (singularSet : Set Vertex))
    (m : ℕ) :
    (∀ p : Diagrams.language.Formula α, Diagrams.depth p ≤ m →
      (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔ m + 8 ≤ S.ncard := by
  have he : (Shape.regular H)ᶜ = Set.range (Subtype.val ∘ t) := P.eight.trans ht.symm
  rw [P.terminal.sample_iff P.one t hs he.le,← he,P.count,add_comm]

theorem Panel.covers : Arrow (P.labels u) (P.labels v) ↔ Edge u v :=
  (apply_covBy_apply_iff P.labels).trans edge_iff.symm

open scoped Classical in
theorem Panel.drop (h : Arrow (P.labels u) (P.labels v)) :
    orbitDimension (P.labels u) - orbitDimension (P.labels v) =
      if v = .pure then 2 else 1 := by
  have hu := Presentation.shift (P.labels u)
  have hv := Presentation.shift (P.labels v)
  rw [P.dim] at hu hv
  have hr : rank u = rank v + (if v = .pure then 2 else 1) := by
    rcases edge_list.mp (P.covers.mp h) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,t,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [node,rank]
  omega

end FiniteHilbert.TernaryCubic
