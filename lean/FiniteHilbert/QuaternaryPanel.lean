import FiniteHilbert.QuaternaryCommon
import FiniteHilbert.QuaternaryDimensions
import FiniteHilbert.SharpSample
import FiniteHilbert.ExceptionalLevel

/-! The two order labellings and the canonical sets for named samples. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

structure Panel (H : HF) where
  labels : Vertex ≃o Classes H
  size : ℕ
  terminal : Shape H size
  one : size * lastSize H = embDim H ^ 2
  dim (v : Vertex) : fiberDimension (labels v) = dimension v

def outputPanel : Panel [1,4,2] :=
  ⟨diagram,8,Terminal.shape (n := 4) (d := 2) (q := 2)
    (by decide) (by decide) (by decide) (by decide),rfl,dimensions⟩

def relationPanel : Panel [1,4,8] :=
  ⟨dualDiagram,2,Terminal.shape (n := 4) (d := 2) (q := 8)
    (by decide) (by decide) (by decide) (by decide),rfl,dual_dimensions⟩

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

theorem Panel.orbit (v : Vertex) : orbitDimension (P.labels v) = dimension v + offset H := by
  rw [orbit_shift,P.dim]

theorem Panel.top (v : Vertex) : P.labels v ∈ topLevel H ↔ dimension v = 15 := by
  have he : maxFiber H = 15 := by
    apply le_antisymm
    · obtain ⟨x,hx⟩ := topLevel_nonempty (H := H) ⟨P.labels (.core 0)⟩
      change fiberDimension x = maxFiber H at hx
      obtain ⟨w,rfl⟩ := P.labels.surjective x
      rw [← hx,P.dim]
      exact dimension_bound _
    have hb := le_maxFiber (P.labels (.core 0))
    rw [P.dim] at hb
    exact hb
  rw [Shape.top_iff_law,P.orbit,he,add_left_inj]

def Panel.fixedSet := Set.range (P.labels ∘ Vertex.core)

theorem Panel.fixed_iff (x : Classes H) :
    x ∈ P.fixedSet ↔ ∃ i, x = P.labels (.core i) :=
  ⟨fun ⟨_,h⟩ ↦ ⟨_,h.symm⟩,fun ⟨_,h⟩ ↦ ⟨_,h.symm⟩⟩

theorem Panel.typical (v : Vertex) :
    P.labels v ∈ CofiniteDiagram.typical (Classes H) ↔ ∃ s, v = .moving s := by
  rw [typical_map,← typical_map diagram,typical_iff]
  exact exists_congr (fun s ↦ show diagram v = diagram (.moving s) ↔ _ from
    diagram.injective.eq_iff)

theorem Panel.regular (v : Vertex) :
    P.labels v ∈ Shape.regular H ↔ ∃ s, v = .moving s := by
  rw [Shape.regular,Set.mem_inter_iff,P.typical,P.top]
  exact and_iff_left_of_imp (by rintro ⟨s,rfl⟩; rfl)

theorem Panel.irregular : (Shape.regular H)ᶜ = P.fixedSet := by
  ext x
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  rw [Set.mem_compl_iff,P.regular,P.fixed_iff]
  cases v <;> simp

theorem Panel.count : P.fixedSet.ncard = 21 := by
  unfold fixedSet
  rw [← Set.image_univ,Set.ncard_image_of_injective _ (P.labels.injective.comp
    (show Function.Injective Vertex.core from fun _ _ ↦ Vertex.core.inj)),Set.ncard_univ,Nat.card_fin]

theorem Panel.single : Shape.exceptionalTop H = {P.labels (.core 0)} := by
  ext x
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  rw [Shape.exceptionalTop,Set.mem_diff,P.top,P.regular,Set.mem_singleton_iff,
    P.labels.injective.eq_iff]
  cases v with
  | core i =>
    simp only [dimension,reduceCtorEq,exists_false,not_false_eq_true,and_true,Vertex.core.injEq]
    revert i
    decide
  | moving t => simp

theorem Panel.elementary_iff :
    (subdiagram S).IsElementary ↔ S.Infinite ∧ P.fixedSet ⊆ S := by
  rw [P.terminal.elementary_iff P.one,P.irregular]

theorem Panel.named_test {α : Type*} [Finite α] (t : α → subdiagram S)
    (hf : S.Finite) (ht : Set.range (Subtype.val ∘ t) = P.fixedSet) (m : ℕ) :
    (∀ p : Diagrams.language.Formula α, Diagrams.depth p ≤ m →
      (p.Realize (Subtype.val ∘ t) ↔ p.Realize t)) ↔ m + 21 ≤ S.ncard := by
  have he : (Shape.regular H)ᶜ = Set.range (Subtype.val ∘ t) := P.irregular.trans ht.symm
  rw [P.terminal.sample_iff P.one t hf he.le,ht,P.count,add_comm]

end FiniteHilbert.Segre.Four
