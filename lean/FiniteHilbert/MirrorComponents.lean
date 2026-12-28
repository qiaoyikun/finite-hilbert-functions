import FiniteHilbert.MirrorGaps

/-!
# Recording a spectrum by its two reflection gaps

Weights fixed by the same scalars form a union of components for both
reflections. Each component requiring a new scalar misses both centers
and costs at least two gaps.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

def pinned (Z : Set ℂ) (a : ℂ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ Z, σ z = z) → σ a = a

theorem pinned_mem {Z : Set ℂ} {a : ℂ} (h : a ∈ Z) : pinned Z a :=
  fun _ he ↦ he a h

theorem pinned_mono {Z Y : Set ℂ} {a : ℂ} (hp : pinned Z a) (h : Z ⊆ Y) :
    pinned Y a := fun σ he ↦ hp σ (fun z hz ↦ he z (h hz))

theorem pinned_mirror {Z : Set ℂ} {c : ℂ} (hc : c ∈ Z) (x : ℂ) :
    pinned Z (2*c-x) ↔ pinned Z x := by
  constructor <;> intro h σ hf <;> have h₂ : σ 2 = 2 := by rw [one_add_one_eq_two.symm,map_add,map_one]
  · have he := h σ hf
    simpa [h₂,hf c hc] using he
  · simp [h₂,hf c hc,h σ hf]

theorem gap_filter (S : Finset ℂ) (c : ℂ) (P : ℂ → Prop) [DecidablePred P]
    (hp : ∀ x, P (2*c-x) ↔ P x) :
    gap (S.filter P) c + gap (S.filter fun x ↦ ¬P x) c = gap S c := by
  have he : ∀ (Q : ℂ → Prop) [DecidablePred Q], (∀ x, Q (2*c-x) ↔ Q x) →
      gap (S.filter Q) c = ∑ x ∈ S.filter Q, if 2*c-x ∉ S then 1 else 0 := by
    intro Q dq h
    unfold gap
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [Finset.mem_filter,h x,(Finset.mem_filter.mp hx).2]
  rw [he P hp, he _ (fun x ↦ not_congr (hp x)),Finset.sum_filter_add_sum_filter_not]
  exact (Finset.card_filter _ _).symm

theorem gap_record (S : Finset ℂ) {t s : ℂ} (h : t ≠ s) :
    ∃ Z : Set ℂ, Z.Finite ∧ t ∈ Z ∧ s ∈ Z ∧ (∀ x ∈ S, pinned Z x) ∧
      2*Z.ncard + (if t ∈ S then 1 else 0) + (if s ∈ S then 1 else 0) ≤
        gap S t + gap S s + 4 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let D : Set ℂ := {t,s}
    have ht : t ∈ D := by simp [D]
    have hs : s ∈ D := by simp [D]
    by_cases hf : ∀ x ∈ S, pinned D x
    · refine ⟨D,Set.finite_singleton s |>.insert t,ht,hs,hf,?_⟩
      have h₂ : D.ncard ≤ 2 := by simpa [D] using Set.ncard_insert_le t {s}
      have := gap_hits S h
      omega
    push_neg at hf
    obtain ⟨x,hx,hf⟩ := hf
    let P := fun z ↦ pinned (insert x D) z ∧ ¬pinned D z
    let A := S.filter P
    let B := S.filter fun z ↦ ¬P z
    have hp : P x := ⟨pinned_mem (Set.mem_insert _ _),hf⟩
    have hm : ∀ c ∈ D, gap A c + gap B c = gap S c := by
      intro c hc
      apply gap_filter
      intro z
      simp only [P,pinned_mirror hc,pinned_mirror (Set.mem_insert_of_mem x hc)]
    have ht' : t ∉ A := fun h ↦ (Finset.mem_filter.mp h).2.2 (pinned_mem ht)
    have hs' : s ∉ A := fun h ↦ (Finset.mem_filter.mp h).2.2 (pinned_mem hs)
    have ha : 2 ≤ gap A t + gap A s :=
      (gap_pair h ⟨x,Finset.mem_filter.mpr ⟨hx,hp⟩⟩).2 ht' hs'
    have hb : B ⊂ S :=
      ⟨Finset.filter_subset _ _,fun he ↦ (Finset.mem_filter.mp (he hx)).2 hp⟩
    obtain ⟨Z,hz,htz,hsz,hf',hc⟩ := ih B hb
    refine ⟨insert x Z,hz.insert _,Set.mem_insert_of_mem _ htz,
      Set.mem_insert_of_mem _ hsz,?_,?_⟩
    · intro z hz'
      by_cases hP : P z
      · exact pinned_mono hP.1 (Set.insert_subset_insert (by
          exact Set.insert_subset htz (Set.singleton_subset_iff.mpr hsz)))
      exact pinned_mono (hf' z (Finset.mem_filter.mpr ⟨hz',hP⟩)) (Set.subset_insert _ _)
    · have he : ∀ c ∈ D, c ∈ B ↔ c ∈ S := by
        intro c he
        simp [B,P,pinned_mem he]
      simp only [he t ht,he s hs] at hc
      have := Set.ncard_insert_le x Z
      have := hm t ht
      have := hm s hs
      omega

end FiniteHilbert.Terminal.Quadrics
