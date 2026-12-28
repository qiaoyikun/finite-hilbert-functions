import FiniteHilbert.FiniteMirrors

/-!
# The parity of the unmatched weights of a finite spectrum

A mirror pairs the matched weights off its center without fixed points.
Two different mirrors cannot both match a nonempty finite spectrum.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

def gap (S : Finset ℂ) (c : ℂ) : ℕ :=
  (S.filter fun x ↦ 2*c-x ∉ S).card

theorem paired_even (c : ℂ) (S : Finset ℂ) (h : ∀ x ∈ S, 2*c-x ∈ S) (hc : c ∉ S) :
    ∃ k, S.card = 2*k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · exact ⟨0,by simp [he]⟩
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    let y := 2*c-x
    have hy : y ∈ S := h x hx
    have hne : y ≠ x := by
      intro e
      apply hc
      rw [show c = x by unfold y at e; linear_combination e / 2]
      exact hx
    let U := (S.erase x).erase y
    have hm : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hne,hy⟩
    have hl : U ⊂ S := ⟨fun _ hz ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2,
      fun e ↦ Finset.notMem_erase x S (Finset.mem_erase.mp (e hx)).2⟩
    have hp : ∀ z ∈ U, 2*c-z ∈ U := by
      intro z hz
      simp only [U,Finset.mem_erase] at hz ⊢
      refine ⟨fun e ↦ hz.2.1 ?_,fun e ↦ hz.1 ?_,h _ hz.2.2⟩
      · unfold y at e
        linear_combination -e
      · unfold y
        linear_combination -e
    obtain ⟨k,hk⟩ := ih U hl hp (fun hh ↦ hc (hl.1 hh))
    unfold U at hk
    rw [Finset.card_erase_of_mem hm,Finset.card_erase_of_mem hx] at hk
    have h2 := Finset.card_pos.mpr (show (S.erase x).Nonempty from ⟨_,hm⟩)
    rw [Finset.card_erase_of_mem hx] at h2
    exact ⟨k+1,by omega⟩

theorem gap_parity (S : Finset ℂ) (c : ℂ) :
    ∃ k : ℕ, S.card = gap S c + (if c ∈ S then 1 else 0) + 2*k := by
  let M := S.filter fun x ↦ 2*c-x ∈ S
  have hm : M.card + gap S c = S.card :=
    Finset.filter_card_add_filter_neg_card_eq_card _
  have h : ∀ x ∈ M.erase c, 2*c-x ∈ M.erase c := by
    intro x hx
    simp only [M,Finset.mem_erase,Finset.mem_filter] at hx ⊢
    refine ⟨fun e ↦ hx.1 ?_,hx.2.2,?_⟩
    · linear_combination -e
    · rw [show 2*c-(2*c-x) = x by ring]
      exact hx.2.1
  obtain ⟨k,hk⟩ := paired_even c _ h (Finset.notMem_erase _ _)
  have he : c ∈ M ↔ c ∈ S := by simp [M,show 2*c-c=c by ring]
  refine ⟨k,?_⟩
  split
  next h' =>
    have hc := he.mpr h'
    rw [Finset.card_erase_of_mem hc] at hk
    have := Finset.card_pos.mpr (show M.Nonempty from ⟨_,hc⟩)
    omega
  next h' =>
    rw [Finset.erase_eq_of_notMem (mt he.mp h')] at hk
    omega

theorem gap_zero {S : Finset ℂ} {c : ℂ} (h : gap S c = 0) :
    ∀ x ∈ (S : Set ℂ), 2*c-x ∈ (S : Set ℂ) := by
  intro x hx
  by_contra hn
  exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩⟩)) h

theorem gap_pair {S : Finset ℂ} {t s : ℂ} (h : t ≠ s) (hne : S.Nonempty) :
    (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤ gap S t + gap S s ∧
    (t ∉ S → s ∉ S → 2 ≤ gap S t + gap S s) := by
  have hp : gap S t ≠ 0 ∨ gap S s ≠ 0 := by
    by_contra! e
    exact h (mirror_unique S.finite_toSet hne (gap_zero e.1) (gap_zero e.2))
  obtain ⟨i,hi⟩ := gap_parity S t
  obtain ⟨j,hj⟩ := gap_parity S s
  split_ifs at * <;> constructor <;> first | omega | (intro h₁ h₂; contradiction)

theorem gap_hits (S : Finset ℂ) {t s : ℂ} (h : t ≠ s) :
    (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤ gap S t + gap S s := by
  by_cases he : S = ∅
  · simp [he]
  exact (gap_pair h (Finset.nonempty_iff_ne_empty.mpr he)).1

end FiniteHilbert.Terminal.Quadrics
