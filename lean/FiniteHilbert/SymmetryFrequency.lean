import FiniteHilbert.OrderRecovery

/-!
# Multiplicities of the five orders with symmetry

The order on five vertices occurs twice at every length from twelve
onward. Each other nonrigid order has at most one representative.
-/

noncomputable section
open HilbertModality FiniteHilbert.Inverse
namespace FiniteHilbert.Symmetry

variable {l : ℕ} {H K : HF}

private theorem multiplicity {p : ℕ × ℕ} {d : OrderShape}
    (hd : decode l p.1 p.2 = d) (he : numbers d = p)
    (h : d ≠ .chain 1) :
    mult l p = if OrderShape.allowed l d then bonus l d + 1 else 0 := by
  rw [mult, fibre_card, solve]
  simp only [hd,he,Prod.mk.eta,if_true,solutions,if_neg h]
  split <;> simp [ordinary,extra_count]

theorem five_mult (l : ℕ) : mult l (5,5) =
    (if 6 ≤ l then 1 else 0) + (if 12 ≤ l then 1 else 0) := by
  rw [multiplicity (l := l) (p := (5,5)) (d := .ladder 1) (by unfold decode; split <;> rfl) rfl (by decide)]
  simp [OrderShape.allowed, bonus]
  split_ifs <;> omega

theorem short_mult (l : ℕ) : mult l (13,22) = if l = 10 then 1 else 0 := by
  rw [multiplicity (l := l) (p := (13,22)) (d := .sevenShort) (by unfold decode; split <;> rfl) rfl (by decide)]
  rfl

theorem long_mult (l : ℕ) : mult l (14,24) = if 12 ≤ l then 1 else 0 := by
  rw [multiplicity (l := l) (p := (14,24)) (d := .sevenLong) (by unfold decode; split <;> rfl) rfl (by decide)]
  rfl

theorem six_mult (l : ℕ) : mult l (6,6) = if l = 12 then 1 else 0 := by
  rw [multiplicity (l := l) (p := (6,6)) (d := .eightB) (by unfold decode; split <;> rfl) rfl (by decide)]
  rfl

theorem ten_mult (l : ℕ) : mult l (10,13) = if 12 ≤ l then 1 else 0 := by
  rw [multiplicity (l := l) (p := (10,13)) (d := .twelve) (by unfold decode; split <;> rfl) rfl (by decide)]
  rfl

end FiniteHilbert.Symmetry
