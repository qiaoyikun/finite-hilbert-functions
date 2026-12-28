import FiniteHilbert.PencilDepthTwo
import FiniteHilbert.OptimalDepth

/-! Why at most one ordinary point can be saved once the depth is at least three. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.BinaryPencil

open Vertex
variable {S : Set (Classes H)} {n : ℕ} {x : Classes H}

theorem top_criterion : x ∈ topLevel H ↔ orbitDimension x = 38 := by
  have he : maxFiber H = 3 := by
    refine le_antisymm (shape.maximum_le.trans (min_le_right _ _)) ?_
    exact (dimensions (regular none)).symm.trans_le (le_maxFiber _)
  rw [Shape.top_iff_law,he]
  rfl

theorem two_specials : Shape.exceptionalTop H =
    {diagram (regular (some 1)),diagram (regular (some (-1)))} := by
  ext a
  obtain ⟨v,rfl⟩ := diagram.surjective a
  rw [Shape.exceptionalTop,Set.mem_diff,top_criterion,← Set.mem_compl_iff,labelled_six]
  cases v <;> simp [six,orbit,level]

theorem minimum_eq (hn : 1 ≤ n) : Shape.minimum H n = n+5 := by
  have h : (Shape.exceptionalTop H).ncard = 2 := by
    rw [two_specials,Set.ncard_pair]
    simp [show (1 : ℂ) ≠ -1 by norm_num]
  rw [Shape.minimum,Shape.demand,labelled_count,h,if_neg (by decide : 2 ≠ 0)]
  omega

theorem same_high {x y : Classes H} (hx : x ∈ topLevel H) (he : Set.Iio x = Set.Iio y)
    (hn : x ≠ y) : x ∈ Shape.regular H := by
  by_contra hr
  have ha : x ∈ Shape.exceptionalTop H := ⟨hx,hr⟩
  rw [two_specials,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl
  · have hp : diagram plus ∈ Set.Iio y := he ▸ (above_plus.mpr rfl :
      diagram plus ∈ Set.Iio (diagram (regular (some 1))))
    exact hn (above_plus.mp hp).symm
  have hm : diagram minus ∈ Set.Iio y := he ▸ (above_minus.mpr rfl :
      diagram minus ∈ Set.Iio (diagram (regular (some (-1)))))
  exact hn (above_minus.mp hm).symm

theorem tests_many_iff (hf : S.Finite) (hn : 3 ≤ n) :
    Tests S n ↔ diagram '' six ⊆ S ∧ n+5 ≤ S.ncard := by
  rw [← labelled_six,← minimum_eq (by omega : 1 ≤ n)]
  refine ⟨fun ht ↦ ?_,fun ⟨hs,h⟩ ↦ Shape.sufficient hs hf h⟩
  have hs := six_forced ht (by omega)
  rw [← labelled_six] at hs
  obtain ⟨g,hg,hm,hl,he⟩ := shape.repetitions (by decide) ht (m := n-1) (by omega)
  have hr (i) : g i ∈ Shape.regular H := by
    let a : Fin (n-1) := ⟨0,by omega⟩
    let b : Fin (n-1) := ⟨1,by omega⟩
    have hj : ∃ j, i ≠ j := by
      by_cases h : i = a
      · exact ⟨b,h.symm ▸ (by simp [a,b] : a ≠ b)⟩
      exact ⟨a,h⟩
    obtain ⟨j,hj⟩ := hj
    exact same_high (hl i) (Shape.match_full (Shape.selected_below hs) (he i j)) (hg.ne hj)
  have hc := count_le hg (hf.inter_of_left (Shape.regular H)) (fun i ↦ ⟨hm i,hr i⟩)
  refine ⟨hs,?_⟩
  rw [minimum_eq (by omega),← Shape.regular_count hs hf,labelled_count]
  omega

end FiniteHilbert.BinaryPencil
