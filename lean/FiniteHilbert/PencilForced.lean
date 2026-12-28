import FiniteHilbert.PencilLevels
import FiniteHilbert.CommonBoundTest
import FiniteHilbert.LevelTests
import FiniteHilbert.SignedRemainder

/-! Depth two already forces all six exceptional classes. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil

open Vertex
variable {S : Set (Classes H)} {n : ℕ} {x : Classes H}

variable (ht : Tests S n) (hn : 2 ≤ n)
include ht hn

theorem pure_forced : diagram Vertex.pure ∈ S := by
  obtain ⟨f,_,hf⟩ := ht.levels (n := 1) (j := 36) (by omega)
    (f := fun _ ↦ diagram Vertex.pure) (Function.injective_of_subsingleton _)
    (fun _ ↦ orbit _)
  exact is_low.mp (hf 0) ▸ (f 0).property

theorem two_high : ∃ x ∈ S, ∃ y ∈ S,
    orbitDimension x = 38 ∧ orbitDimension y = 38 ∧ x ≠ y := by
  let f : Fin 2 → Classes H := fun i ↦ diagram (regular (some i.val))
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.ext (by simpa [f] using he)
  obtain ⟨g,hg,hl⟩ := ht.levels hn hi (j := 38) fun _ ↦ orbit _
  exact ⟨_,(g 0).property,_,(g 1).property,hl 0,hl 1,
    fun he ↦ zero_ne_one (hg (Subtype.ext he))⟩

theorem triple_forced : diagram triple ∈ S := by
  have he : ∃ z ∈ S, orbitDimension z = 37 ∧
      ∀ y ∈ S, orbitDimension y = 38 → z < y := by
    apply (ht.commonFrom hn (j := 37) (k := 38) false).mp
    refine ⟨diagram triple,orbit _,fun y hy ↦ ?_⟩
    obtain ⟨t,rfl⟩ := is_high.mp hy
    exact above_triple t
  obtain ⟨z,hz,hj,hb⟩ := he
  obtain ⟨x,hx,y,hy,hi,hk,hxy⟩ := two_high ht hn
  have h₁ := hb x hx hi
  have h₂ := hb y hy hk
  rcases is_middle.mp hj with rfl|rfl|rfl
  · exact hz
  · exact (hxy ((above_plus.mp h₁).trans (above_plus.mp h₂).symm)).elim
  exact (hxy ((above_minus.mp h₁).trans (above_minus.mp h₂).symm)).elim

theorem escape (hx : x ∈ S) (hi : orbitDimension x = 38) :
    ∃ y ∈ S, orbitDimension y = 37 ∧ ¬ y < x := by
  by_contra! h
  obtain ⟨z,_,he⟩ :=
    (ht.commonFrom hn (j := 38) (k := 37) true).mpr ⟨x,hx,hi,h⟩
  exact not_both (he (diagram plus) (orbit _)) (he (diagram minus) (orbit _))

theorem double_forced : diagram plus ∈ S ∧ diagram minus ∈ S := by
  have h₀ (z) (hz : z ∈ S) (hi : orbitDimension z = 38) :
      diagram plus ∈ S ∧ ¬ diagram plus < z ∨ diagram minus ∈ S ∧ ¬ diagram minus < z := by
    obtain ⟨w,hw,hj,he⟩ := escape ht hn hz hi
    rcases is_middle.mp hj with rfl|rfl|rfl
    · obtain ⟨t,rfl⟩ := is_high.mp hi
      exact (he (above_triple t)).elim
    · exact .inl ⟨hw,he⟩
    exact .inr ⟨hw,he⟩
  obtain ⟨z,hz,_,_,hi,_⟩ := two_high ht hn
  rcases h₀ z hz hi with ⟨hp,_⟩|⟨hm,_⟩
  · obtain ⟨w,hw,he⟩ := ht.above hn middle_moves hp (orbit _)
    have hr := above_plus.mp he
    exact ⟨hp,((h₀ w hw (hr.symm ▸ orbit _)).resolve_left fun h ↦ h.2 he).1⟩
  obtain ⟨w,hw,he⟩ := ht.above hn middle_moves hm (orbit _)
  have hr := above_minus.mp he
  exact ⟨((h₀ w hw (hr.symm ▸ orbit _)).resolve_right fun h ↦ h.2 he).1,hm⟩

theorem six_forced : diagram '' six ⊆ S := by
  obtain ⟨hp,hm⟩ := double_forced ht hn
  obtain ⟨x,hx,he⟩ := ht.above hn middle_moves hp (orbit _)
  obtain ⟨y,hy,hf⟩ := ht.above hn middle_moves hm (orbit _)
  rw [above_plus.mp he] at hx
  rw [above_minus.mp hf] at hy
  rintro _ ⟨v,hv,rfl⟩
  simp only [six,Set.mem_insert_iff,Set.mem_singleton_iff] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl
  exacts [pure_forced ht hn,triple_forced ht hn,hp,hm,hx,hy]

end FiniteHilbert.BinaryPencil
