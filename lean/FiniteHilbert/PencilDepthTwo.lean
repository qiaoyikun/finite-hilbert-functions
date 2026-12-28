import FiniteHilbert.PencilForced
import FiniteHilbert.PencilPartner

/-! A subdiagram passes depth two exactly when it contains all six exceptions. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil

open Vertex
variable {S : Set (Classes H)} {n : ℕ} {x : Classes H}

variable {t : Option ℂ}

theorem outside_six (hs : diagram '' six ⊆ S) (hx : x ∉ S) :
    ∃ t : Option ℂ, x = diagram (regular t) ∧ t ≠ some 1 ∧ t ≠ some (-1) := by
  obtain ⟨v,rfl⟩ := diagram.surjective x
  have hv : v ∉ six := fun h ↦ hx (hs ⟨_,h,rfl⟩)
  cases v <;> simp_all [six]

theorem high_in_six (hs : diagram '' six ⊆ S) :
    diagram (regular (some 1)) ∈ S ∧ diagram (regular (some (-1))) ∈ S :=
  ⟨hs ⟨_,by simp [six],rfl⟩,hs ⟨_,by simp [six],rfl⟩⟩

theorem match_fixed (hs : diagram '' six ⊆ S) (hx : diagram (regular t) ∉ S)
    (v : Vertex) (hv : diagram v ∈ S) :
    ∃ y ∈ S, Diagrams.Link (diagram (regular t)) (diagram v) y (diagram v) := by
  obtain ⟨hp,hm⟩ := high_in_six hs
  have ht : t ≠ some 1 := fun he ↦ hx (he.symm ▸ hp)
  have ht' : t ≠ some (-1) := fun he ↦ hx (he.symm ▸ hm)
  have hn : (1 : ℂ) ≠ -1 := by norm_num
  cases v with
  | plus => exact ⟨_,hm,high_link rfl (by simp [below_iff,Below,ht,hn.symm])⟩
  | regular a =>
    have ha : a ≠ t := fun he ↦ hx (he ▸ hv)
    by_cases hb : a = some 1
    · exact ⟨_,hm,high_link rfl (by simp [below_iff,Below,ha,hb,ht.symm,hn])⟩
    exact ⟨_,hp,high_link rfl (by simp [below_iff,Below,ha,hb])⟩
  | _ => exact ⟨_,hp,high_link rfl (by simp [below_iff,Below,ht',hn])⟩

theorem tests_two_iff : Tests S 2 ↔ diagram '' six ⊆ S := by
  refine ⟨fun ht ↦ six_forced ht le_rfl,fun hs ↦ tests_two ?_ ?_⟩
  · intro a ha
    obtain ⟨t,rfl,_⟩ := outside_six hs ha
    refine ⟨_,(high_in_six hs).1,match_high _ _,fun v ↦ ?_⟩
    obtain ⟨u,hu⟩ := match_high (some 1) t v
    exact ⟨u,hu.symm⟩
  intro a ha b hb
  obtain ⟨t,rfl,_⟩ := outside_six hs ha
  obtain ⟨v,rfl⟩ := diagram.surjective b
  exact match_fixed hs ha v hb

end FiniteHilbert.BinaryPencil
