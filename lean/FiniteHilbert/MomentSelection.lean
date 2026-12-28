import FiniteHilbert.FirstMaximum
import FiniteHilbert.ProjectedRoots

/-! Maximize the number of different projection values using coefficients alone. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}

theorem support_sample (u : Fin d → ℂ) (t : ℕ) :
    BinaryForms.support (sample u t) = (signals u).image (eval (t : ℂ)) := by
  rw [signals,Finset.image_image]
  rfl

theorem sample_bound (u : Fin d → ℂ) (t : ℕ) :
    distinct (sample u t) ≤ (signals u).card := by
  rw [distinct,support_sample]
  exact Finset.card_image_le

theorem sample_eq (u : Fin d → ℂ) (t : ℕ) :
    distinct (sample u t) = (signals u).card ↔
    Set.InjOn (eval (t : ℂ)) (signals u : Set ℂ[X]) := by
  rw [distinct,support_sample,Finset.card_image_iff]

def limit (d s : ℕ) := s.choose 2 * (d-1)

theorem full_sample (u : Fin d → ℂ) :
    ∃ t ≤ limit d (distinct u), distinct (sample u t) = (signals u).card := by
  have he : ∀ p ∈ signals u, p.natDegree ≤ d-1 := by
    intro p hp
    obtain ⟨i,rfl⟩ := mem_signals.mp hp
    exact signal_degree u i
  obtain ⟨t,ht,hi⟩ := separating he
    (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (signals_card u)))
  exact ⟨t,ht,(sample_eq u t).mpr hi⟩

def System.select (S : System d K) (f : Cached (Array K)) :=
  let s := S.score
  seek (fun t ↦ (S.row f t).score) s (limit d s)

def System.choice (S : System d K) := (S.select S.vectors).1

theorem Represents.maximizes (h : Represents φ S u) :
    Maximizes (fun t ↦ BinaryForms.distinct (sample (-u) t))
      (limit d (BinaryForms.distinct (-u))) (S.select S.vectors) := by
  have he : (fun t ↦ (S.row S.vectors t).score) =
      fun t ↦ BinaryForms.distinct (sample (-u) t) :=
    funext fun t ↦ (h.row t).score
  rw [System.select,h.score,← distinct_neg u,he]
  exact seek_spec (fun i ↦ (sample_bound _ i).trans (signals_card _)) _

theorem Represents.chosen (h : Represents φ S u) :
    BinaryForms.distinct (sample (-u) S.choice) = (signals (-u)).card := by
  obtain ⟨t,ht,he⟩ := full_sample (-u)
  refine le_antisymm (sample_bound _ _) ?_
  rw [← he,System.choice,h.maximizes.value]
  exact h.maximizes.bound t ht

theorem Represents.separates (h : Represents φ S u) :
    Set.InjOn (eval (S.choice : ℂ)) (signals (-u) : Set ℂ[X]) :=
  (sample_eq _ _).mp h.chosen

end FiniteHilbert.Moments
