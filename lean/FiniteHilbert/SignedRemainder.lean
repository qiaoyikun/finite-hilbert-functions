import FiniteHilbert.SignedValencies
import FiniteHilbert.TerminalOneField

/-!
# The six exceptional classes and the two common specializations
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

open CofiniteDiagram Presentation

theorem maximal_iff (v : Vertex) : IsMax v ↔ ∃ t, v = regular t := by
  constructor
  · intro h
    cases v with
    | pure => exact (h.not_lt (show Vertex.pure < triple by simp [lt_iff_le_not_ge,below_iff,Below])).elim
    | triple => exact (h.not_lt (show triple < regular none by simp [lt_iff_le_not_ge,below_iff,Below])).elim
    | plus => exact (h.not_lt (show plus < regular (some 1) by simp [lt_iff_le_not_ge,below_iff,Below])).elim
    | minus => exact (h.not_lt (show minus < regular (some (-1)) by simp [lt_iff_le_not_ge,below_iff,Below])).elim
    | regular t => exact ⟨t,rfl⟩
  rintro ⟨t,rfl⟩ w hw
  have he : regular t = w := by simpa [below_iff,Below] using hw
  exact he.ge

theorem common_iff_pencil (v : Vertex) :
    v ∈ common Vertex ↔ v = Vertex.pure ∨ v = triple := by
  have ht : triple ∈ common Vertex := by
    refine Set.Infinite.mono (s := Set.range regular) ?_
      ((Set.infinite_range_iff (fun _ _ h ↦ regular.inj h)).mpr inferInstance)
    rintro _ ⟨t,rfl⟩
    simp [lt_iff_le_not_ge,below_iff,Below]
  have hp : Vertex.pure ∈ common Vertex :=
    common_lower _ (show Vertex.pure ≤ triple by simp [below_iff,Below]) ht
  have h₁ : plus ∉ common Vertex := by
    intro h
    apply h
    rw [show Set.Ioi plus = {regular (some 1)} by
      ext w; cases w <;> simp [lt_iff_le_and_ne,below_iff,Below]]
    exact Set.finite_singleton _
  have h₂ : minus ∉ common Vertex := by
    intro h
    apply h
    rw [show Set.Ioi minus = {regular (some (-1))} by
      ext w; cases w <;> simp [lt_iff_le_and_ne,below_iff,Below]]
    exact Set.finite_singleton _
  have hr (t : Option ℂ) : regular t ∉ common Vertex := by
    intro hr
    obtain ⟨w,hw⟩ := Set.Infinite.nonempty hr
    exact ((maximal_iff _).mpr ⟨t,rfl⟩).not_lt hw
  cases v <;> simp [hp,ht,h₁,h₂,hr]

def six : Set Vertex := {Vertex.pure,triple,plus,minus,regular (some 1),regular (some (-1))}

theorem typical_pencil (v : Vertex) : v ∈ typical Vertex ↔ v ∉ six := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (maximal_iff _).mp h.1
    have h₁ : ¬plus < regular t := fun hp ↦ (by
      have := (common_iff_pencil plus).mp ((common_iff h).mp hp)
      simp at this)
    have h₂ : ¬minus < regular t := fun hp ↦ (by
      have := (common_iff_pencil minus).mp ((common_iff h).mp hp)
      simp at this)
    simp [lt_iff_le_and_ne,below_iff,Below] at h₁ h₂
    simp [six,h₁,h₂]
  intro hn
  cases v with
  | regular t =>
    simp [six] at hn
    refine ⟨(maximal_iff _).mpr ⟨t,rfl⟩,Set.ext fun b ↦ ?_⟩
    rw [common_iff_pencil]
    cases b <;> simp [lt_iff_le_and_ne,below_iff,Below,hn.1,hn.2]
  | _ => simp [six] at hn

theorem marked_eq : common (Classes H) = {diagram Vertex.pure,diagram triple} := by
  ext a
  obtain ⟨v,rfl⟩ := diagram.surjective a
  simp [common_map,common_iff_pencil]

theorem regular_eq : Terminal.Shape.regular H = typical (Classes H) := by
  refine Set.inter_eq_self_of_subset_left ?_
  intro a ha
  obtain ⟨v,rfl⟩ := diagram.surjective a
  obtain ⟨t,rfl⟩ := (maximal_iff v).mp ((typical_map diagram _).mp ha).1
  apply (le_maxFiber _).antisymm
  have h₃ : maxFiber H ≤ 3 := shape.maximum_le.trans (min_le_right _ _)
  rw [dimensions]
  exact h₃

theorem labelled_six : (Terminal.Shape.regular H)ᶜ = diagram '' six := by
  ext a
  obtain ⟨v,rfl⟩ := diagram.surjective a
  simp [regular_eq,typical_map,typical_pencil]

theorem six_count : six.ncard = 6 := by
  rw [six,Set.ncard_insert_of_notMem (by simp),Set.ncard_insert_of_notMem (by simp),
    Set.ncard_insert_of_notMem (by simp),Set.ncard_insert_of_notMem (by simp),
    Set.ncard_pair (by simp [show (1 : ℂ) ≠ -1 by norm_num])]

theorem labelled_count : (Terminal.Shape.regular H)ᶜ.ncard = 6 := by
  rw [labelled_six,Set.ncard_image_of_injective _ diagram.injective,six_count]

end FiniteHilbert.BinaryPencil
