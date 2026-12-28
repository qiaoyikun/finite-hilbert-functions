import FiniteHilbert.ScalarModels

/-!
# One binary relation with a pure leading term

Keep the positive words of degree at most d except x^d. The replacement
for x^d can be any vector with the required image in the algebra.
The dimension hypothesis is supplied by the frame.
-/

noncomputable section
open HilbertModality FiniteHilbert.ScalarTail
open HilbertModality.Binary (Gen)
namespace FiniteHilbert.SingleBinary

abbrev Index (d : ℕ) := Idx (d-1) (d+1)
abbrev Base (d m : ℕ) := Frame (d-1) (d+1) m

variable {d m : ℕ} (B : Base d m) (r : Vec m)

def word (p q : ℕ) : Vec m :=
  if hq : 0 < q then
    if h : p+q < d+1 then B (.inr (mixed p q hq h)) else 0
  else if p = d then r else P B p

def product : Law m :=
  Words.table B fun i j ↦ word B r (xp i + xp j) (yp i + yp j)

theorem product_basis (i j) :
    product B r (B i) (B j) = word B r (xp i + xp j) (yp i + yp j) :=
  Words.table_apply _ _ _ _

variable {A : LocalModel} {x y : A.carrier} {p q : ℕ}

theorem beyond (g : Gen A x y) (hn : maximal A ^ (d+1) = ⊥) (h : d < p+q) :
    x^p*y^q = 0 := by
  have hz : x^p*y^q ∈ maximal A ^ (p+q) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _) (Ideal.pow_mem_pow g.right _)
  have he := Ideal.pow_le_pow_right h hz
  rwa [hn,Ideal.mem_bot] at he

theorem read_word (g : Gen A x y) (hn : maximal A ^ (d+1) = ⊥)
    (hr : read B A x y r = x^d) (hp : 0 < p+q) :
    read B A x y (word B r p q) = x^p*y^q := by
  rw [word]
  split
  · split
    · rw [read_basis,xp_mixed,yp_mixed]
    rw [map_zero,beyond g hn (by omega)]
  have hq : q = 0 := by omega
  subst q
  rw [pow_zero,mul_one]
  split
  · subst p
    exact hr
  rcases lt_or_gt_of_ne (show p ≠ d from by assumption) with h|h
  · rw [P,dif_pos ⟨by omega,by omega⟩,read_basis,xp,yp,pow_zero,mul_one,
      Nat.sub_add_cancel (by omega : 1 ≤ p)]
  rw [P_stop B (by omega),map_zero]
  simpa using (beyond (q := 0) g hn h).symm


theorem models {L : HF} (B : Base d (radicalDim L)) (r : Vec (radicalDim L))
    (ha : HasHilbert A L) (g : Gen A x y) (hn : maximal A ^ (d+1) = ⊥)
    (hr : read B A x y r = x^d) : ModelsLaw A (product B r) := by
  refine Words.models_pair ha g B (read B A x y) ?_ ?_ ?_ ?_
  · exact ⟨word B r 1 0,by rw [read_word B r g hn hr (by decide),pow_one,pow_zero,mul_one]⟩
  · exact ⟨word B r 0 1,by rw [read_word B r g hn hr (by decide),pow_zero,pow_one,one_mul]⟩
  · intro i
    rw [read_basis]
    have h : x^(xp i)*y^(yp i) ∈ maximal A^(xp i+yp i) := by
      rw [pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow g.left _) (Ideal.pow_mem_pow g.right _)
    exact Ideal.pow_le_self (pos i).ne' h
  intro i j
  rw [product_basis,read_word B r g hn hr (by have := pos i; omega),read_basis,read_basis,
    pow_add,pow_add,mul_mul_mul_comm]

end FiniteHilbert.SingleBinary
