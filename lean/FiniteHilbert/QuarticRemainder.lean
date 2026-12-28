import FiniteHilbert.QuarticHasse
import FiniteHilbert.TerminalOneField

/-!
# The marked exceptional diagram of a binary quartic

The four exceptional vertices form a diamond. Only the bottom and
the triple root lie in the strict lower set shared by almost all classes.
-/
noncomputable section
open HilbertModality FiniteHilbert.CofiniteDiagram FiniteHilbert.Presentation
namespace FiniteHilbert.TerminalQuartic
open Vertex

variable {L : HF} (e : Vertex ≃o Classes L)

theorem common_quartic (v : Vertex) :
    v ∈ common Vertex ↔ v = Vertex.pure ∨ v = triple := by
  have ht : triple ∈ common Vertex := by
    refine Set.Infinite.mono (s := Set.range regular) ?_
      ((Set.infinite_range_iff (fun _ _ h ↦ regular.inj h)).mpr inferInstance)
    rintro _ ⟨t,rfl⟩
    exact ((edge_iff _ _).mp (show edge (regular t) triple from trivial)).1
  have hp : Vertex.pure ∈ common Vertex :=
    common_lower _ ((edge_iff _ _).mp (show edge triple Vertex.pure from trivial)).1.le ht
  have hd : double ∉ common Vertex := by
    intro hd
    apply hd
    have he : Set.Ioi double = {regular (some special)} := by
      ext w
      cases w <;> simp [lt_iff_le_and_ne,le_def,Below]
    rw [he]
    exact Set.finite_singleton _
  have hr (t : Option ℂ) : regular t ∉ common Vertex := by
    intro hr
    obtain ⟨w,hw⟩ := Set.Infinite.nonempty hr
    cases w <;> simp [lt_iff_le_and_ne,le_def,Below] at hw
  cases v <;> simp [hp,ht,hd,hr]

def four : Set Vertex := {Vertex.pure,triple,double,regular (some special)}

theorem typical_quartic (v : Vertex) : v ∈ typical Vertex ↔ v ∉ four := by
  constructor
  · intro h
    have hm := (maximal_iff v).mp ((diagram.isMax_apply).mpr h.1)
    obtain ⟨t,rfl⟩ := hm
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro (he|he|he|he) <;> try contradiction
    apply ((common_quartic double).mp ((common_iff h).mp
      (show double < regular t from by rw [he]; simp [lt_iff_le_and_ne,le_def,Below]))).elim <;> simp
  intro hn
  cases v with
  | regular t =>
    simp only [four,Set.mem_insert_iff,Set.mem_singleton_iff] at hn
    have ht : t ≠ some special := fun he ↦ hn (.inr (.inr (.inr (congrArg regular he))))
    refine ⟨diagram.isMax_apply.mp ((maximal_iff _).mpr ⟨t,rfl⟩),Set.ext fun b ↦ ?_⟩
    rw [common_quartic]
    cases b <;> simp [lt_iff_le_and_ne,le_def,Below,ht]
  | _ => simp [four] at hn

theorem four_count : four.ncard = 4 := by
  rw [four,Set.ncard_insert_of_notMem (by simp),Set.ncard_insert_of_notMem (by simp),
    Set.ncard_pair (by simp)]

theorem four_eq : exceptional (Classes L) = e '' four := by
  ext a
  obtain ⟨v,rfl⟩ := e.surjective a
  rw [exceptional,Set.mem_compl_iff,typical_map,typical_quartic]
  simp [e.injective.eq_iff]

theorem marked_eq : common (Classes L) = {e Vertex.pure,e triple} := by
  ext a
  obtain ⟨v,rfl⟩ := e.surjective a
  simp [common_map,common_quartic,e.injective.eq_iff]

variable (hd : ∀ v, fiberDimension (e v) = 1 + level v)
include hd

theorem regular_quartic : Terminal.Shape.regular L = typical (Classes L) := by
  refine Set.inter_eq_self_of_subset_left ?_
  intro a ha
  obtain ⟨v,rfl⟩ := e.surjective a
  obtain ⟨t,rfl⟩ := (maximal_iff v).mp (diagram.isMax_apply.mpr ((typical_map e _).mp ha).1)
  obtain ⟨a,ha⟩ := topLevel_nonempty (show Nonempty (Classes L) from ⟨e Vertex.pure⟩)
  obtain ⟨v,rfl⟩ := e.surjective a
  apply (le_maxFiber _).antisymm
  rw [← (show fiberDimension (e v) = maxFiber L from ha),hd,hd]
  cases v <;> simp [level]

theorem labelled_four : (Terminal.Shape.regular L)ᶜ = e '' four := by
  rw [regular_quartic e hd]
  exact four_eq e

theorem labelled_count : (Terminal.Shape.regular L)ᶜ.ncard = 4 := by
  rw [labelled_four e hd,Set.ncard_image_of_injective _ e.injective,four_count]

end FiniteHilbert.TerminalQuartic
