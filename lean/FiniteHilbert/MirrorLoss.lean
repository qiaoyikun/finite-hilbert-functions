import FiniteHilbert.MirrorComponents

/-!
# Geometric multiplicities at two centers

Each level set of the multiplicity function has its own parity constraint.
Only its support requires scalar parameters.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

def loss (S : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) : ℕ :=
  ∑ x ∈ S, (m x - m (2*c-x))

theorem loss_level (S : Finset ℂ) (m : ℂ → ℕ) (h : ∀ x, 0 < m x → x ∈ S)
    (c : ℂ) :
    loss S m c = gap (S.filter fun x ↦ 0 < m x) c + loss S (fun x ↦ m x - 1) c := by
  unfold loss gap
  rw [Finset.card_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have he : ∀ a : ℂ, a ∈ S.filter (fun y ↦ 0 < m y) ↔ 0 < m a :=
    fun a ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun ha ↦ Finset.mem_filter.mpr ⟨h a ha,ha⟩⟩
  simp only [he]
  split_ifs <;> omega

theorem loss_hits (S : Finset ℂ) (m : ℂ → ℕ) (hs : ∀ x, 0 < m x → x ∈ S)
    {t s : ℂ} (h : t ≠ s) (n : ℕ) (hn : ∀ x, m x ≤ n) :
    m t + m s ≤ loss S m t + loss S m s := by
  induction n generalizing m with
  | zero =>
    have := hn t
    have := hn s
    omega
  | succ n ih =>
    have ht := ih (fun x ↦ m x - 1) (fun x hx ↦ hs x (by dsimp at hx; omega))
      (fun x ↦ by dsimp; have := hn x; omega)
    dsimp only at ht
    have he := gap_hits (S.filter fun x ↦ 0 < m x) h
    have he' : ∀ a : ℂ, a ∈ S.filter (fun y ↦ 0 < m y) ↔ 0 < m a :=
      fun a ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,fun ha ↦ Finset.mem_filter.mpr ⟨hs a ha,ha⟩⟩
    simp only [he'] at he
    rw [loss_level S m hs t,loss_level S m hs s]
    split_ifs at he <;> omega

theorem loss_record (S : Finset ℂ) (m : ℂ → ℕ) (hs : ∀ x, x ∈ S ↔ 0 < m x)
    {t s : ℂ} (h : t ≠ s) (n : ℕ) (hn : ∀ x, m x ≤ n) :
    ∃ Z : Set ℂ, Z.Finite ∧ t ∈ Z ∧ s ∈ Z ∧ (∀ x ∈ S, pinned Z x) ∧
      2*Z.ncard + m t + m s ≤ loss S m t + loss S m s + 4 := by
  obtain ⟨Z,hz,ht,hs',hp,hc⟩ := gap_record S h
  refine ⟨Z,hz,ht,hs',hp,?_⟩
  have he := loss_hits S (fun x ↦ m x - 1)
    (fun x hx ↦ (hs x).mpr (by dsimp at hx; omega)) h n (fun x ↦ by dsimp; have := hn x; omega)
  dsimp only at he
  have hf : S.filter (fun x ↦ 0 < m x) = S := Finset.filter_true_of_mem
    (fun x hx ↦ (hs x).mp hx)
  rw [loss_level S m (fun x ↦ (hs x).mpr) t,loss_level S m (fun x ↦ (hs x).mpr) s,hf]
  simp only [hs] at hc
  split_ifs at hc <;> omega

end FiniteHilbert.Terminal.Quadrics
