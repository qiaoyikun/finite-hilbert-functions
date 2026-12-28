import FiniteHilbert.CubicPencilDual
import FiniteHilbert.TerminalOneTopology

/-!
# The topological quotient of the actual spaces of classes
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

theorem closed_pencil (S : Set (Classes H)) :
    IsClosed S ↔ S = Set.univ ∨ (S.Finite ∧ IsLowerSet S) :=
  shape.one_closed (by decide) S

theorem closed_quartic (S : Set (Classes TerminalQuartic.H)) :
    IsClosed S ↔ S = Set.univ ∨ (S.Finite ∧ IsLowerSet S) := by
  have h : Terminal.Shape TerminalQuartic.H 4 :=
    Terminal.Query.shape_of_valid (n := 2) (d := 4) (q := 1) (by decide)
  exact h.one_closed (by decide) S

theorem continuous_involution : Continuous involution := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  rw [closed_pencil]
  rcases (closed_pencil _).mp hs with rfl | ⟨hf,hl⟩
  · exact .inl (Set.preimage_univ)
  exact .inr ⟨hf.preimage involution.injective.injOn,fun _ _ h hx ↦ hl (involution.monotone h) hx⟩

theorem project_mono : Monotone project :=
  fun _ _ h ↦ project_le.mpr (.inl h)

theorem continuous_project : Continuous project := by
  apply continuous_iff_isClosed.mpr
  intro S hs
  rw [closed_pencil]
  rcases (closed_quartic _).mp hs with rfl | ⟨hf,hl⟩
  · exact .inl (Set.preimage_univ)
  refine .inr ⟨?_,fun _ _ h hx ↦ hl (project_mono h) hx⟩
  choose f hf' using onto
  apply ((hf.image f).union (hf.image (involution ∘ f))).subset
  intro a ha
  rcases project_fiber.mp (hf' (project a)).symm with he|he
  · exact Or.inl ⟨_,ha,he.symm⟩
  · exact Or.inr ⟨_,ha,he.symm⟩

theorem closed_project : IsClosedMap project := by
  intro S hS
  rw [closed_quartic]
  rcases (closed_pencil _).mp hS with rfl | ⟨hf,hl⟩
  · exact .inl (Set.image_univ.trans onto.range_eq)
  refine .inr ⟨hf.image _,?_⟩
  rintro _ b h ⟨a,ha,rfl⟩
  obtain ⟨b,rfl⟩ := onto b
  rcases project_le.mp h with hb|hb
  · exact ⟨_,hl hb ha,rfl⟩
  refine ⟨involution b,hl ?_ ha,project_fiber.mpr (.inr rfl)⟩
  exact (involution.monotone hb).trans_eq (twice a)

theorem quotient_project : Topology.IsQuotientMap project :=
  closed_project.isQuotientMap continuous_project onto

theorem open_project : IsOpenMap project := by
  intro S hS
  have he : project ⁻¹' (project '' S) = S ∪ involution ⁻¹' S := by
    ext a
    exact ⟨fun ⟨b,hb,h⟩ ↦ (project_fiber.mp h).elim (fun e ↦ .inl (e ▸ hb))
      (fun e ↦ .inr (show involution a ∈ S from e ▸ hb)),
      fun h ↦ h.elim (fun ha ↦ ⟨a,ha,rfl⟩)
        (fun ha ↦ ⟨_,ha,project_fiber.mpr (.inr rfl)⟩)⟩
  rw [← quotient_project.isOpen_preimage,he]
  exact hS.union (hS.preimage continuous_involution)

end FiniteHilbert.BinaryPencil
