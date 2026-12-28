import FiniteHilbert.HeavyOrder
import FiniteHilbert.ProfileFibres

/-! Eligibility depends only on weights. Exchanges within one
projective profile lift through the forgetful map above the threshold. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}
open Presentation
variable {A B : Classes H}

theorem eligible_of_profile (h : SameProfile v u) (hi : Eligible n v i) :
    ∃ j, Eligible n u j := by
  have hp := (weightCount_pos (u := v) (m := mult v i)).mpr ⟨i,rfl⟩
  rw [h.2] at hp
  obtain ⟨j,hj⟩ := weightCount_pos.mp hp
  exact ⟨j,by rwa [Eligible,hj]⟩

theorem range_of_key (h : D.key A = D.key B) (ha : A ∈ Set.range (forget D he hn)) :
    B ∈ Set.range (forget D he hn) := by
  obtain ⟨v,rfl⟩ := D.onto A
  obtain ⟨u,rfl⟩ := D.onto B
  rw [Subtype.ext_iff,D.key_map,D.key_map,profileData_eq] at h
  obtain ⟨i,hi⟩ := (image_iff D he hn v).mp ha
  exact (image_iff D he hn u).mpr (eligible_of_profile h hi)

theorem heavy_lt (hb : 2*n ≤ d) (x y : Punctured he) :
    forget D he hn x < forget D he hn y ↔ x.val < y.val := by
  rw [lt_iff_le_not_ge,heavy_le D he hn hb,heavy_le D he hn hb]
  exact lt_iff_le_not_ge.symm

theorem heavy_twins (hb : 2*n ≤ d) (x y : Punctured he)
    (ht : Twins (forget D he hn x) (forget D he hn y)) : Twins x.val y.val := by
  constructor
  · intro z
    by_cases hz : z = origin (lower n) he.le
    · subst z
      exact iff_of_true (lt_of_le_of_ne (least _ he _) (Ne.symm x.property))
        (lt_of_le_of_ne (least _ he _) (Ne.symm y.property))
    let a : Punctured he := ⟨z,hz⟩
    exact ((heavy_lt D he hn hb a x).symm.trans (ht.below _)).trans (heavy_lt D he hn hb a y)
  · intro z
    by_cases hz : z = origin (lower n) he.le
    · subst z
      exact iff_of_false (not_lt_of_ge (least _ he _)) (not_lt_of_ge (least _ he _))
    let a : Punctured he := ⟨z,hz⟩
    exact ((heavy_lt D he hn hb x a).symm.trans (ht.above _)).trans (heavy_lt D he hn hb y a)
  have hh := ht.dimension
  rw [orbit_shift,orbit_shift] at hh
  rw [orbit_shift,orbit_shift,dimension D he hn x,dimension D he hn y,Nat.add_right_cancel hh]

end FiniteHilbert.BinaryForms.Marked
