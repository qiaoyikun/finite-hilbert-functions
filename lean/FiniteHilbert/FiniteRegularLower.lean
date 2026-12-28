import FiniteHilbert.NormalizedSupport
import FiniteHilbert.AlphabetRecords

/-! Finiteness of each regular lower set, with an explicit bound depending only on size and support. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

def regularBelow (x : Classes [1,n,2]) :=
  {y : Classes [1,n,2] | y ≤ x ∧ y ∉ SingularPencil.locus n}

theorem represented_word (hx : Represents L x) (h : y ∈ regularBelow x) :
    ∃ w : Alphabet (rootsOf L) n, Represents (recordOf w) y := by
  obtain ⟨M,hy⟩ := (Segre.regular_iff y).mp h.2
  obtain ⟨N,hN,hs⟩ := normalized_support hx hy h.1
  have hn := (admissible_size hN.properties.1).trans hN.properties.2.le
  obtain ⟨w,hw⟩ := (record_iff (show 0 < n by omega)).mpr
    ⟨hN.properties.1.1,hs,hN.properties.2⟩
  exact ⟨w,hw.symm ▸ hN⟩

theorem regular_bound (hx : Represents L x) :
    (regularBelow x).Finite ∧
    (regularBelow x).ncard ≤ (rootsOf L).card * ((rootsOf L).card + 1) ^ (n-1) := by
  choose g hg using fun y : regularBelow x ↦ represented_word hx y.property
  have hi : Function.Injective g := by
    intro y z he
    have hy := hg y
    rw [he] at hy
    exact Subtype.ext (hy.unique (hg z))
  refine ⟨Set.finite_coe_iff.mp (Finite.of_injective g hi),?_⟩
  change Nat.card (regularBelow x) ≤ _
  exact (Nat.card_le_card_of_injective g hi).trans (by
    rw [Nat.card_eq_fintype_card]
    simp [Alphabet,Fintype.card_fun,mul_comm])

theorem regular_finite (x : Classes [1,n,2]) : (regularBelow x).Finite := by
  by_cases h : x ∈ SingularPencil.locus n
  · exact Set.finite_empty.subset fun y hy ↦ (hy.2 (SingularPencil.lower n hy.1 h)).elim
  obtain ⟨_,hx⟩ := (Segre.regular_iff x).mp h
  exact (regular_bound hx).1

theorem interval_finite (hy : Represents M y) (x : Classes [1,n,2]) :
    (Set.Icc y x).Finite :=
  (regular_finite x).subset fun _ h ↦ ⟨h.2,fun hz ↦ hy.regular (SingularPencil.lower n h.1 hz)⟩

end FiniteHilbert.Segre.Collision
