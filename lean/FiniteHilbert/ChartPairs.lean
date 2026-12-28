import FiniteHilbert.ChartSeparation

/-! Count the solutions of the cleared equality in an arbitrary characteristic-zero field. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}

def pair (a : K) := {b | b^2 = a^2}
def mates (a : K) := {b | p a^3*q b^2 = p b^3*q a^2}

omit [CharZero K] in
theorem pair_eq (a : K) : pair a = {a,-a} := by
  ext b
  simp [pair,sq_eq_sq_iff_eq_or_eq_neg]

omit [CharZero K] in
theorem pair_finite (a : K) : (pair a).Finite := by
  rw [pair_eq]
  exact (Set.finite_singleton _).insert _

theorem pair_card (h : a ≠ 0) : (pair a).ncard = 2 := by
  rw [pair_eq]
  exact Set.ncard_pair ((neg_ne_self K K).mpr h).symm

omit [CharZero K] in
theorem pair_disjoint (h : a^2 ≠ b^2) : Disjoint (pair a) (pair b) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ h (Eq.trans (Eq.symm hx) hy)

theorem mates_pair (h : p a = 0 ∨ q a = 0) : mates a = pair a := by
  have hs : 3*p a + q a = 4 := by unfold p q; ring
  ext b
  change p a^3*q b^2 = p b^3*q a^2 ↔ b^2 = a^2
  rcases h with h | h
  · have hq : q a ≠ 0 := fun e ↦ by rw [h,e] at hs; norm_num at hs
    rw [h,zero_pow (by decide),zero_mul,eq_comm,mul_eq_zero,
      or_iff_left (pow_ne_zero _ hq),pow_eq_zero_iff (by decide)]
    unfold p at h ⊢
    constructor
    · intro he
      linear_combination (he-h)/3
    intro he
    rwa [he]
  have hp : p a ≠ 0 := fun e ↦ by rw [h,e] at hs; norm_num at hs
  rw [h,zero_pow (by decide),mul_zero,mul_eq_zero,or_iff_right (pow_ne_zero _ hp),
    pow_eq_zero_iff (by decide)]
  unfold q at h ⊢
  constructor
  · intro he
    linear_combination (h-he)/9
  intro he
  rwa [he]

theorem mates_three (hq : q a ≠ 0) :
    mates a = pair a ∪ pair (left a) ∪ pair (right a) := by
  ext b
  exact (squares hq).trans or_assoc.symm

theorem mates_count (h : Good (a+1)) :
    (mates a).Finite ∧ (mates a).ncard = if p a = 0 ∨ q a = 0 then 2 else 6 := by
  split
  · rename_i he
    rw [mates_pair he]
    exact ⟨pair_finite _,pair_card (centered_good h).1⟩
  rename_i he
  push_neg at he
  obtain ⟨h₁,h₂,h₃⟩ := separate h he.1 he.2
  obtain ⟨ha,hb,hc⟩ := nonzero_triple h he.2
  rw [mates_three he.2]
  have hf := (pair_finite a).union (pair_finite (left a))
  refine ⟨hf.union (pair_finite _),?_⟩
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨pair_disjoint h₂,pair_disjoint h₃⟩) hf (pair_finite _),
    Set.ncard_union_eq (pair_disjoint h₁) (pair_finite _) (pair_finite _),
    pair_card ha,pair_card hb,pair_card hc]

end FiniteHilbert.Segre.Four.Chart
