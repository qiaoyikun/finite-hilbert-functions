import FiniteHilbert.RootCoordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Ordered triples in the support without repetitions
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K L : Type*}

def choices (s : Finset K) (t : K → Finset L) : Finset (K × L) :=
  (s.sigma t).map (Equiv.sigmaEquivProd K L).toEmbedding

theorem mem_choices {s : Finset K} {t : K → Finset L} {x : K} {y : L} :
    (x,y) ∈ choices s t ↔ x ∈ s ∧ y ∈ t x := by
  simp [choices]

theorem card_choices (s : Finset K) (t : K → Finset L) (n : ℕ)
    (h : ∀ x ∈ s, (t x).card = n) : (choices s t).card = s.card * n := by
  rw [choices,Finset.card_map,Finset.card_sigma]
  simp [Finset.sum_congr rfl h]

variable [DecidableEq K]

def frames (s : Finset K) : Finset (K × K × K) :=
  choices s fun a ↦ choices (s.erase a) fun b ↦ (s.erase a).erase b

theorem mem_frames {s : Finset K} {a b c : K} :
    (a,b,c) ∈ frames s ↔ Triple a b c ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  simp only [frames,mem_choices,Finset.mem_erase,Triple]
  aesop

theorem card_frames (s : Finset K) :
    (frames s).card = s.card * (s.card - 1) * (s.card - 2) := by
  rw [Nat.mul_assoc]
  apply card_choices
  intro a ha
  have he := Finset.card_erase_of_mem ha
  rw [← he]
  apply card_choices
  intro b hb
  rw [Finset.card_erase_of_mem hb,he]
  omega

end FiniteHilbert.BinaryForms
