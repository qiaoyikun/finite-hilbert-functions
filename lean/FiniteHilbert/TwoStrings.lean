import FiniteHilbert.WordBasis

/-!
# Two strings of monomials

The basis consists of x,...,x^e and y,...,x^(b-1)y. The end relation
is x^b y = c x^(b+1). Each term of y² is either pure or mixed.
The two string lengths need not agree.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.TwoStrings

abbrev Idx (e b : ℕ) := Fin e ⊕ Fin b
abbrev Frame (e b d : ℕ) := Basis (Idx e b) ℂ (Vec d)

inductive Term
  | pure (n : ℕ) (a : ℂ)
  | mixed (n : ℕ) (a : ℂ)

structure Rule where
  tip : ℂ
  terms : List Term

/-- A pure term with index n represents x^(n+1). A mixed one represents x^n y. -/
def Allowed (e b : ℕ) : Term → Prop
  | .pure n _ => 1 ≤ n ∧ e ≤ b+n
  | .mixed n _ => 1 ≤ n

structure Valid (e b : ℕ) (L : Rule) : Prop where
  width : b ≤ e+1
  endRel : L.tip = 0 ∨ e ≤ b+1
  square : ∀ t ∈ L.terms, Allowed e b t

variable {e b d : ℕ} (B : Frame e b d) (L : Rule)

def P (i : ℕ) : Vec d := if hi : i < e then B (.inl ⟨i,hi⟩) else 0

def Y (i : ℕ) : Vec d :=
  if hi : i < b then B (.inr ⟨i,hi⟩) else L.tip • P B i

def value (i : ℕ) : Term → Vec d
  | .pure n a => a • P B (i+n)
  | .mixed n a => a • Y B L (i+n)

def square (i : ℕ) := (L.terms.map (value B L i)).sum

def products : Idx e b → Idx e b → Vec d
  | .inl i, .inl j => P B (i.val+j.val+1)
  | .inl i, .inr j => Y B L (i.val+j.val+1)
  | .inr i, .inl j => Y B L (i.val+j.val+1)
  | .inr i, .inr j => square B L (i.val+j.val)

def law := Words.table B (products B L)

theorem on_basis (i j : Idx e b) : law B L (B i) (B j) = products B L i j :=
  Words.table_apply B _ _ _

theorem comm (u v : Vec d) : law B L u v = law B L v u := by
  apply Words.comm B _ u v
  rintro (i|i) (j|j) <;> simp only [on_basis, products, Nat.add_comm i.val j.val]

theorem P_fin (i : Fin e) : P B i.val = B (.inl i) := by simp [P]

theorem Y_fin (i : Fin b) : Y B L i.val = B (.inr i) := by simp [Y]

theorem P_zero {i : ℕ} (hi : e ≤ i) : P B i = 0 := dif_neg hi.not_gt

theorem Y_end {i : ℕ} (hi : b ≤ i) : Y B L i = L.tip • P B i := dif_neg hi.not_gt

theorem Y_zero (h : Valid e b L) {i : ℕ} (hi : b < i) : Y B L i = 0 := by
  rw [Y_end B L hi.le]
  rcases h.endRel with hz | hd
  · rw [hz, zero_smul]
  · rw [P_zero B (hd.trans hi), smul_zero]

theorem square_zero (h : Valid e b L) {i : ℕ} (hi : b ≤ i) : square B L i = 0 := by
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  have ha := h.square _ ht
  cases t with
  | pure n a =>
    rw [value, P_zero B (ha.2.trans (Nat.add_le_add_right hi _)), smul_zero]
  | mixed n a =>
    change 1 ≤ n at ha
    rw [value, Y_zero B L h (by omega), smul_zero]

theorem pp (i j : ℕ) : law B L (P B i) (P B j) = P B (i+j+1) := by
  by_cases hi : i < e
  · by_cases hj : j < e
    · rw [P, dif_pos hi, P, dif_pos hj, on_basis]
      rfl
    rw [P_zero B (le_of_not_gt hj), map_zero, P_zero B (by omega)]
  rw [P_zero B (le_of_not_gt hi), map_zero, LinearMap.zero_apply, P_zero B (by omega)]

theorem py (h : Valid e b L) (i j : ℕ) :
    law B L (P B i) (Y B L j) = Y B L (i+j+1) := by
  by_cases hj : j < b
  · by_cases hi : i < e
    · rw [P, dif_pos hi, Y, dif_pos hj, on_basis]
      rfl
    rw [P_zero B (le_of_not_gt hi), map_zero, LinearMap.zero_apply,
      Y_end B L (by have := h.width; omega), P_zero B (by omega), smul_zero]
  rw [Y_end B L (le_of_not_gt hj), map_smul, pp, Y_end B L (by omega)]

theorem yp (h : Valid e b L) (i j : ℕ) :
    law B L (Y B L i) (P B j) = Y B L (i+j+1) := by rw [comm, py B L h, Nat.add_comm j i]

theorem yy (h : Valid e b L) (i j : ℕ) :
    law B L (Y B L i) (Y B L j) = square B L (i+j) := by
  by_cases hi : i < b
  · by_cases hj : j < b
    · rw [Y, dif_pos hi, Y, dif_pos hj, on_basis]
      rfl
    rw [Y_end B L (le_of_not_gt hj), map_smul, yp B L h, Y_zero B L h (by omega),
      smul_zero, square_zero B L h (by omega)]
  rw [Y_end B L (le_of_not_gt hi), map_smul, LinearMap.smul_apply, py B L h,
    Y_zero B L h (by omega), smul_zero, square_zero B L h (by omega)]

theorem sqP (h : Valid e b L) (i j : ℕ) :
    law B L (square B L i) (P B j) = square B L (i+j+1) := by
  have he (t : Term) : law B L (value B L i t) (P B j) = value B L (i+j+1) t := by
    cases t with
    | pure n a =>
      rw [value, map_smul, LinearMap.smul_apply, pp, value, show i+n+j+1 = i+j+1+n by omega]
    | mixed n a =>
      rw [value, map_smul, LinearMap.smul_apply, yp B L h, value, show i+n+j+1 = i+j+1+n by omega]
  change (law B L).flip (P B j) _ = _
  rw [square, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ he t)

theorem sqY (h : Valid e b L) (i j : ℕ) :
    law B L (square B L i) (Y B L j) = law B L (square B L (i+j)) (Y B L 0) := by
  have he (t : Term) : law B L (value B L i t) (Y B L j) =
      law B L (value B L (i+j) t) (Y B L 0) := by
    cases t with
    | pure n a =>
      simp only [value, map_smul, LinearMap.smul_apply, py B L h, Nat.add_zero,
        show i+n+j = i+j+n by omega]
    | mixed n a =>
      simp only [value, map_smul, LinearMap.smul_apply, yy B L h, Nat.add_zero,
        show i+n+j = i+j+n by omega]
  change (law B L).flip (Y B L j) (square B L i) =
    (law B L).flip (Y B L 0) (square B L (i+j))
  simp only [square, map_list_sum, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ ↦ he t)

theorem assoc (h : Valid e b L) (u v w : Vec d) :
    law B L (law B L u v) w = law B L u (law B L v w) := by
  apply Words.assoc B _ u v w
  intro i j k
  conv_rhs => rw [comm]
  rcases i with i|i <;> rcases j with j|j <;> rcases k with k|k <;>
    simp only [← P_fin B, ← Y_fin B L, pp, py B L h, yp B L h, yy B L h, sqP B L h]
  all_goals try rw [sqY B L h, sqY B L h (j.val+k.val) i.val]
  all_goals simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end FiniteHilbert.TwoStrings
