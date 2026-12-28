import FiniteHilbert.InitialCubic
import FiniteHilbert.UnorderedCubic

/-!
# Dimensions for two or three moving pairs

The bounds for a k-plane are N₃(n-k) + k(k-1)(n-2k)/2 + (k³-k)/3.
Only k = 2 and k = 3 are needed here.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable {U : Submodule ℂ V}

def starts (k : ℕ) : Finset (Triple (Fin k)) :=
  Finset.univ.filter fun p ↦ p.2.1 < p.1 ∧ p.2.1 ≤ p.2.2

def pairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p ↦ p.1 < p.2

theorem two_sizes : (starts 2).card = 2 ∧ (pairs 2).card = 1 := by decide

theorem three_sizes : (starts 3).card = 8 ∧ (pairs 3).card = 3 := by decide

theorem range_size {ι α : Type} [Fintype ι] (f : ι → α) :
    (Set.range f).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ,Nat.card_eq_fintype_card]

variable [FiniteDimensional ℂ V]

theorem Moves.controls (h : Moves A U) (t : ℂ) :
    let n := finrank ℂ V
    let k := finrank ℂ U
    Bounds A t (monomialCount (n-k) 3 + (starts k).card + (pairs k).card * (n-2*k)) := by
  let n := finrank ℂ V
  let k := finrank ℂ U
  obtain ⟨W,Z,e⟩ := h.split
  have hw : finrank ℂ W = n-k := by
    have := e.rankW
    dsimp [n,k]
    omega
  have hz : finrank ℂ Z = n-2*k := by
    have := e.rankW
    have := e.rankZ
    dsimp [n,k]
    omega
  let b := finBasis ℂ U
  let d := finBasis ℂ Z
  let f : ↥(starts k) → Triple V := fun p ↦
    (A (b p.val.1).val,(b p.val.2.1).val,(b p.val.2.2).val)
  let g : ↥(pairs k) × Fin (finrank ℂ Z) → Triple V := fun p ↦
    (A (b p.1.val.1).val,(b p.1.val.2).val,(d p.2).val)
  obtain ⟨S,hS,hs,hg⟩ := restriction_set (A := A) (t := t) W
  refine ⟨S ∪ Set.range f ∪ Set.range g,
    (hS.union (Set.finite_range f)).union (Set.finite_range g),?_,?_⟩
  · refine (Set.ncard_union_le _ _).trans <| Nat.add_le_add
      ((Set.ncard_union_le _ _).trans <| Nat.add_le_add ?_ ?_) ?_
    · rwa [hw] at hs
    · simpa only [Fintype.card_coe] using range_size f
    simpa only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,hz] using range_size g
  intro C hc
  have h₀ := hg C (fun p hp ↦ hc p (.inl (.inl hp)))
  apply C.from_initial e h₀
  apply C.initial b d e h₀
  · intro i j l hji hjl
    let p : ↥(starts k) :=
      ⟨(i,j,l),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hji,hjl⟩⟩
    exact hc _ (.inl (.inr (Set.mem_range_self p)))
  intro i j l hij
  let p : ↥(pairs k) := ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij⟩⟩
  exact hc _ (.inr (Set.mem_range_self (p,l)))

end FiniteHilbert.Terminal.Cubic
