import FiniteHilbert.BlockSelections
import FiniteHilbert.LevelAction

/-! Joint conjugates of a tuple of distinct marked roots. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {ι : Type} {w : ι → Fin (d+1)} {x y : ι → ℂ}

def markedRoots (u : Vec d) (t : ℕ) (w : ι → Fin (d+1)) :=
  selections (fun m : Fin (d+1) ↦ level u t m.val) w

theorem markedRoots_finite (ht : Separates u t) (w : ι → Fin (d+1)) :
    (markedRoots u t w).Finite :=
  selections_finite (B := fun m : Fin (d+1) ↦ level u t m.val)
    (fun ha hb ↦ Fin.ext (level_unique ht ha hb)) w

theorem markedRoots_card [Finite ι] (ht : Separates u t) (w : ι → Fin (d+1)) :
    (markedRoots u t w).ncard =
      ∏ m : Fin (d+1), (level u t m.val).card.descFactorial (Nat.card {i // w i = m}) :=
  selections_card (B := fun m : Fin (d+1) ↦ level u t m.val)
    (fun ha hb ↦ Fin.ext (level_unique ht ha hb)) w

theorem markedRoots_subset (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hx : x ∈ markedRoots u t w) : conjugates L x ⊆ markedRoots u t w := by
  rintro _ ⟨σ,hσ,rfl⟩
  exact ⟨σ.injective.comp hx.1,fun i ↦ level_action hL hσ (hx.2 i)⟩

variable (hu : IndependentSupport k u) (ht : Separates u t)
  (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hK : L ≤ coefficientField k u)

include hu ht hL hK

theorem markedRoots_partial (hx : x ∈ markedRoots u t w) (hy : y ∈ markedRoots u t w)
    (s : Finset ι) : ∃ σ, Fixes L ∅ σ ∧ ∀ i ∈ s, σ (x i) = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Fixes.refl _ _,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hs,he⟩ := ih
    obtain ⟨τ,hr,hf⟩ := level_swap hu ht (level_action hL hs (hx.2 i)) (hy.2 i)
    refine ⟨_,hs.trans (τ := τ) ⟨fun z hz ↦ hr.1 z (hK hz),hr.2⟩,?_⟩
    intro j hj
    change τ (σ (x j)) = y j
    have aux (j) : τ (σ (x j)) = Equiv.swap (σ (x i)) (y i) (σ (x j)) := by
      obtain ⟨a,_,ha⟩ := mem_level_iff.mp (level_action hL hs (hx.2 j))
      rw [← ha,hf]
    rw [aux]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Equiv.swap_apply_left _ _
    have hne : j ≠ i := fun e ↦ hi (e ▸ hj)
    rw [Equiv.swap_apply_of_ne_of_ne (mt (fun e ↦ hx.1 (σ.injective e)) hne)
      (fun e ↦ hne (hy.1 ((he j hj).symm.trans e))),he j hj]

theorem markedRoots_orbit [Finite ι] (hx : x ∈ markedRoots u t w) :
    conjugates L x = markedRoots u t w := by
  letI := Fintype.ofFinite ι
  refine Set.Subset.antisymm (markedRoots_subset hL hx) ?_
  intro y hy
  obtain ⟨σ,hσ,he⟩ := markedRoots_partial hu ht hL hK hx hy Finset.univ
  exact ⟨σ,hσ,funext fun i ↦ he i (Finset.mem_univ _)⟩

end FiniteHilbert.Moments
