import FiniteHilbert.FixedRegularTarget
import FiniteHilbert.FixedLimitClasses
import FiniteHilbert.EssentialMinorSizes

/-! The exact minimum sizes for ordered closure are those for class recognition. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.SymSq.Fixed

open Minors Segre Segre.Deformation
variable {n k : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}

open FiniteHilbert.SingularPencil FiniteHilbert.Segre.MinorSharp

def Decides (n : ℕ) (S : Set ℕ) : Prop :=
  ∀ {A B : Projection n 2} {a b : Classes [1,n,2]}, law A ∈ FiniteHilbert.orbit a →
    law B ∈ FiniteHilbert.orbit b → a ∉ locus n → b ∉ locus n →
      (Limit A B ↔ ∀ k ∈ S, system B k ≤ system A k)

theorem selected {S : Set ℕ} (hn : 2 ≤ n) (hs : ∀ k, required n k → k ∈ S)
    (ha : Function.Surjective A) (hb : Function.Surjective B) (hg : ¬ Singular B) :
    Limit A B ↔ ∀ k ∈ S, system B k ≤ system A k := by
  refine ⟨fun e k _ ↦ e.inclusion k,fun he ↦ (regular_target hg).mpr ?_⟩
  intro k hk ht
  by_cases hc : 2 ≤ k
  · exact he _ (hs k ⟨hc,hk,ht⟩)
  rw [show k = 1 by omega,first_space ha,first_space hb]

theorem decides_iff {S : Set ℕ} (hn : 2 ≤ n) :
    Decides n S ↔ ∀ k, required n k → k ∈ S := by
  constructor
  · intro hd k hk
    by_contra hm
    obtain ⟨A,B,a,b,w⟩ := witness hk
    have u := (hd w.repA w.repB w.regA w.regB).mpr
      fun i hi ↦ (w.rest i (fun e ↦ hm (e ▸ hi))).ge
    have v := (hd w.repB w.repA w.regB w.regA).mpr
      fun i hi ↦ (w.rest i (fun e ↦ hm (e ▸ hi))).le
    exact w.distinct (le_antisymm (v.le w.repB w.repA) (u.le w.repA w.repB))
  intro hs _ _ _ _ ha hb _ hg
  exact selected hn hs (surj_of_orbit ha) (surj_of_orbit hb) (mt (in_locus hb).mpr hg)

theorem decides_recognizes {S : Set ℕ} (hn : 2 ≤ n) : Decides n S ↔ Recognizes n S :=
  (decides_iff hn).trans (recognizes_iff hn).symm

end FiniteHilbert.SymSq.Fixed
