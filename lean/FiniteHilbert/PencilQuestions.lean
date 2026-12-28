import FiniteHilbert.QuaternaryProbes

/-! The exact cost of recognizing fixed vertices by single-level incomparable witnesses. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

def sees (i : Fin 21) (k : ℕ) := detects i k ∨ k = 15 ∧ ¬ Under i 1

instance (i : Fin 21) (k : ℕ) : Decidable (sees i k) := by unfold sees; infer_instance

def pairs : Fin 5 → Fin 21 × Fin 21 := ![(11,14),(10,13),(2,3),(12,13),(7,8)]
def choices : Fin 5 → List ℕ := ![[7,9],[10],[11],[12],[13,14,15] ]

theorem pairs_same (l : Fin 5) :
    fixedDim (pairs l).1 = fixedDim (pairs l).2 ∧ (pairs l).1 ≠ (pairs l).2 := by
  revert l
  decide

theorem sees_bound {i k} (h : sees i k) : k ≤ 15 := by
  rcases h with ⟨j,rfl,_⟩|⟨rfl,_⟩
  · exact dimension_bound (.core j)
  exact le_rfl

theorem distinguishes_pair (l : Fin 5) (k : ℕ)
    (h : ¬ (sees (pairs l).1 k ↔ sees (pairs l).2 k)) : k ∈ choices l := by
  by_cases hl : k < 16
  · exact (by decide +kernel : ∀ a : Fin 5, ∀ b : Fin 16,
      ¬ (sees (pairs a).1 b.val ↔ sees (pairs a).2 b.val) →
        b.val ∈ choices a) l ⟨k,hl⟩ h
  exact (h (iff_of_false (fun e ↦ hl (Nat.lt_succ_of_le (sees_bound e)))
    (fun e ↦ hl (Nat.lt_succ_of_le (sees_bound e))))).elim

theorem choices_disjoint {l m : Fin 5} {k : ℕ}
    (hl : k ∈ choices l) (hm : k ∈ choices m) : l = m := by
  have hk : k ∈ [7,9,10,11,12,13,14,15] := by
    fin_cases l <;> simp [choices] at hl <;> simp <;> omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert l m <;> decide

def complete {ι : Type*} (d : ι → ℕ) :=
  ∀ i j, fixedDim i = fixedDim j → (∀ z, sees i (d z) ↔ sees j (d z)) → i = j

set_option maxHeartbeats 3000000 in
theorem complete_lists (a b : ℕ) (ha : a ∈ choices 0) (hb : b ∈ choices 4) :
    complete (![a,10,11,12,b] : Fin 5 → ℕ) := by
  change a ∈ [7,9] at ha
  change b ∈ [13,14,15] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> unfold complete <;> decide +kernel

variable {ι : Type*} {d : ι → ℕ}

theorem complete_iff : complete d ↔ ∀ l, ∃ z, d z ∈ choices l := by
  constructor
  · intro h l
    by_contra! hn
    have hh := pairs_same l
    exact hh.2 (h _ _ hh.1 (fun z ↦ by_contra fun e ↦ hn z (distinguishes_pair l _ e)))
  intro h i j he hp
  obtain ⟨a,ha⟩ := h 0
  obtain ⟨b,hb⟩ := h 4
  obtain ⟨u,hu⟩ := h 1
  obtain ⟨v,hv⟩ := h 2
  obtain ⟨w,hw⟩ := h 3
  have hu' : d u = 10 := List.mem_singleton.mp hu
  have hv' : d v = 11 := List.mem_singleton.mp hv
  have hw' : d w = 12 := List.mem_singleton.mp hw
  apply complete_lists _ _ ha hb i j he
  rw [← hu',← hv',← hw']
  intro z
  fin_cases z
  exacts [hp a,hp u,hp v,hp w,hp b]

theorem five_needed [Finite ι] (h : complete d) : 5 ≤ Nat.card ι := by
  choose f hf using complete_iff.mp h
  have hi : Function.Injective f := fun i j he ↦ choices_disjoint (he ▸ hf i) (hf j)
  simpa using Nat.card_le_card_of_injective f hi

theorem five_suffice : complete levels :=
  complete_iff.mpr fun l ↦ ⟨l,(by decide : ∀ i, levels i ∈ choices i) l⟩

end FiniteHilbert.Segre.Four
