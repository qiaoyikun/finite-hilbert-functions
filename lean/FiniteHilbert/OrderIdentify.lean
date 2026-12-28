import FiniteHilbert.OrderShape
import FiniteHilbert.ChainProfile

/-!
# Recovering a finite specialization order from its three counts

Put b = 2v - e. A short binary row has v + 5 = 2b. A long
binary row can meet this line only at t = 1 or t = 2. At the
second intersection only, the maximal chain count is needed.
-/

open HilbertModality
namespace FiniteHilbert.OrderShape

/-- This decoder is only specified on triples coming from the finite table. -/
def identify (v e c : ℕ) : OrderShape :=
  let b := 2*v-e
  if e+1 = v then .chain v
  else if v+5 = 2*b ∧ (v ≠ 9 ∨ c = 4) then .ladder (b-4)
  else if 9 ≤ b ∨ (v,e) = (9,11) then .triangle ((b-3)/2)
  else if b = 7 ∧ 16 ≤ v then .layers ((v-16)/6)
  else match v with
    | 13 => .sevenShort
    | 14 => .sevenLong
    | 6 => .eightB
    | 9 => .eightC
    | 8 => .pencil
    | 18 => .nineTail
    | _ => .twelve

theorem chain_identify (v c : ℕ) (hv : 1 ≤ v) : identify v (v-1) c = .chain v := by
  unfold identify
  rw [if_pos (by omega)]

theorem ladder_identify (t : ℕ) (ht : 1 ≤ t) :
    identify (2*(t+1)+1) (3*(t+1)-1) (t+1) = .ladder t := by
  simp only [identify]
  rw [if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

theorem layers_identify (m c : ℕ) :
    identify (6*(m+3)-2) (12*(m+3)-11) c = .layers m := by
  simp only [identify, Prod.mk.injEq]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  congr 1
  omega

private theorem triangle_large (t v e c : ℕ) (ht : 3 ≤ t)
    (hv : 2*v = (t+1)*(t+4)) (he : e+(t+1)+(1+t+1) = 2*v) :
    identify v e c = .triangle t := by
  have h : 2*(2*v-e) < v+5 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul] at hv
    have := Nat.mul_le_mul_right t ht
    omega
  simp only [identify]
  rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inl (by omega))]
  congr 1
  omega

theorem triangle_identify (t : ℕ) (ht : 1 ≤ t) :
    identify ((t+1)*(t+4)/2) ((t+1)^2+(t+1)-1) (Flags.fastCatalan (t+1)) =
      (if t = 1 then .ladder 1 else .triangle t) := by
  by_cases h : t = 1
  · subst t
    decide
  by_cases h' : t = 2
  · subst t
    decide
  rw [if_neg h, ← (Binary.triangle_counts t).1, ← (Binary.triangle_counts t).2]
  exact triangle_large _ _ _ _ (by omega) (by
    simpa only [show 2*(1+1)+t = t+4 by omega] using Binary.rows_vertices 1 t)
    (Binary.rows_covers 1 t)

theorem identify_row {H : HF} (r : Row H) :
    identify r.numbers.1 r.numbers.2 (r.chainProfile.map Prod.snd).sum = r.orderShape := by
  cases r
  case f2 n _ hn _ => exact chain_identify n _ (by omega)
  case f3 n hn => exact chain_identify n _ (by omega)
  case f4zero t _ => exact chain_identify (t+1) _ (by omega)
  case f4one t ht => exact ladder_identify t ht
  case f4long t _ ht _ => exact triangle_identify t ht
  case f10 m hm => exact layers_identify m _
  all_goals rfl

/-- The third argument is dispensable everywhere except at one pair. -/
theorem identify_independent {v e : ℕ} (h : (v,e) ≠ (9,11)) (c c' : ℕ) :
    identify v e c = identify v e c' := by
  have he : (v+5 = 2*(2*v-e) ∧ (v ≠ 9 ∨ c = 4)) ↔
      (v+5 = 2*(2*v-e) ∧ (v ≠ 9 ∨ c' = 4)) := by
    simp only [ne_eq, Prod.mk.injEq] at h
    omega
  simp only [identify,he]

end FiniteHilbert.OrderShape
