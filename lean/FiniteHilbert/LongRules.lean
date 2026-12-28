import FiniteHilbert.StringNormal

/-!
# Normal forms on the long binary plateau

We retain a term x^(s+r+1) at the last position of row r. A translation
of y removes this term. Keeping it makes both families of arcs uniform.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.Binary.Long
open TwoStrings

structure Cell (a r k : ℕ) : Prop where
  start : 1 ≤ r
  width : r ≤ a
  positive : 1 ≤ k
  last : k ≤ r+1

structure Tail (a s : ℕ) : Prop where
  width : 2 ≤ a
  length : 2*a ≤ s+2

theorem Tail.le {a s : ℕ} (h : Tail a s) : a ≤ s := by
  have := h.width
  have := h.length
  omega

def rule (s r k : ℕ) : Rule := ⟨0, [.mixed r 1, .pure (s+k-1) 1]⟩

variable {a s r k : ℕ} {A : LocalModel} {x y : A.carrier}

theorem valid (h : Tail a s) (c : Cell a r k) : Valid (a+s) a (rule s r k) := by
  refine ⟨by omega,.inl rfl,?_⟩
  simp [rule, Allowed]
  have := h.le
  have := h.width
  have := c.start
  have := c.positive
  omega

theorem presentation_iff (hk : 1 ≤ k) :
    Presentation A x y (a+s) a (rule s r k) ↔
    Gen A x y ∧ x^(a+s+1) = 0 ∧ x^a*y = 0 ∧ y^2 = x^r*y+x^(s+k) := by
  have he : s+k-1+1 = s+k := by omega
  constructor
  · rintro ⟨g,h,hb,hs⟩
    simp only [rule, zero_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      termAt, one_smul, add_zero, he] at hb hs
    exact ⟨g,h,hb,hs⟩
  rintro ⟨g,h,hb,hs⟩
  exact ⟨g,h,by simpa [rule] using hb,by simpa [rule,termAt,he] using hs⟩

theorem stop_mix (hm : x^a*y = 0) {i : ℕ} (hi : a ≤ i) : x^i*y = 0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [pow_add, mul_assoc, hm, mul_zero]

theorem pure_unit (h : Tail a s) (ha : HasHilbert A (hilbert a s))
    (g : Gen A x y) (hm : x^a*y = 0) (hd : Direction A x) : x^(a+s) ≠ 0 := by
  have hb : maximal A^(a+s) ≠ ⊥ := by
    intro he
    have he' := (powerSpace_bot_iff A _).mpr he
    have hh := ha.power_rank (a+s)
    rw [he', finrank_bot, show a+s = a+s-1+1 by have := h.width; omega, tail_sum] at hh
    have := h.width
    omega
  intro hz
  apply hb
  have h1 := h.width
  have h2 := h.le
  let j := a+s-1
  have hj : a+s = j+1 := by unfold j; omega
  rw [hj] at hz ⊢
  rw [hd.powers]
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Ideal.mem_span_singleton_mul.mp hv
  obtain ⟨c,d,rfl⟩ := g.write _ hu
  rw [mul_add, mul_left_comm (x^j) c, ← pow_succ, hz, mul_left_comm (x^j) d,
    stop_mix hm (by omega : a ≤ j), mul_zero, mul_zero, add_zero]
  exact Submodule.zero_mem _

/-- The numerical lower bounds on the exponents follow from the two
independent generators and the nonzero last power. -/
theorem exponents (h : Tail a s) (ha : HasHilbert A (hilbert a s))
    (g : Gen A x y) (hm : x^a*y = 0) {j : ℕ} (he : y^2 = x^r*y + x^j) :
    1 ≤ r ∧ s+1 ≤ j := by
  have hr : layerRank A 1 = 2 := rank_two ha (by have := h.width; omega : 0 < a)
  have hj : 1 ≤ j := by
    by_contra! hn
    have hu : x^j ∈ maximal A := by
      rw [← add_sub_cancel_left (x^r*y) (x^j), ← he, pow_two]
      exact (maximal A).sub_mem (Ideal.mul_mem_left _ _ g.right) (Ideal.mul_mem_left _ _ g.right)
    rw [show j = 0 by omega, pow_zero] at hu
    exact hu isUnit_one
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hh := independent (x := x) (y := y) (u := x^i) (v := x^r)
    (by simpa using g.left) (by simpa using g.right) (by simpa only [pow_one] using g.write)
    hr (by rw [← pow_succ, add_comm (x^(i+1)), ← he]; exact Ideal.pow_mem_pow g.right 2)
  have hr' : 1 ≤ r := by
    by_contra! hn
    have hb := hh.2
    rw [show r = 0 by omega, pow_zero] at hb
    exact hb isUnit_one
  have hd : Direction A x := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hr'
    refine direction g ⟨x^l*y+x^i,(maximal A).add_mem (Ideal.mul_mem_left _ _ g.right) hh.1,?_⟩
    rw [he,pow_succ' x l,pow_succ' x i,mul_add,mul_assoc]
  have hv : x^(a+(i+1)) = 0 := by
    rw [pow_add]
    linear_combination (y-x^r)*hm - x^a*he
  exact ⟨hr',by
    by_contra! hn
    exact pure_unit h ha g hm hd (pow_eq_zero_of_le (by omega : a+(i+1) ≤ a+s) hv)⟩

theorem translate (h : Tail a s) (g : Gen A x y) (hx : x^(a+s+1) = 0)
    (hm : x^a*y = 0) (l : ℕ) (he : y^2 = x^r*y+x^(r+(s+1+l))) :
    ∃ z, Presentation A x z (a+s) a (rule s r (r+1)) := by
  let D := x^(s+1)*(x^l-1)
  have hd : x^r*D = x^(r+(s+1+l))-x^(s+(r+1)) := by
    unfold D
    rw [mul_sub, mul_one, ← pow_add, mul_sub, ← pow_add, ← pow_add,
      show r+(s+1) = s+(r+1) by omega]
  have hm' : x^a*D = 0 := by
    unfold D
    rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, hx, zero_mul]
  have hy : D*y = 0 := by
    unfold D
    rw [mul_right_comm, stop_mix hm (by have := h.le; omega : a ≤ s+1), zero_mul]
  have hz : D^2 = 0 := by
    unfold D
    rw [mul_pow, ← pow_mul, pow_eq_zero_of_le (by have := h.le; omega : a+s+1 ≤ (s+1)*2)
      hx, zero_mul]
  refine ⟨y+D, (presentation_iff (by omega)).mpr ⟨?_,hx,?_,?_⟩⟩
  · convert g.shear (-(x^s*(x^l-1))) using 1
    unfold D
    rw [pow_succ]
    ring
  · rw [mul_add,hm,hm',add_zero]
  linear_combination he + 2*hy + hz - hd

theorem normalized (h : Tail a s) (ha : HasHilbert A (hilbert a s)) :
    ∃ r k, Cell a r k ∧ ∃ x y, Presentation A x y (a+s) a (rule s r k) := by
  obtain ⟨g₀,hr,hr'⟩ := show ∃ t, a = t+2 ∧ 2*t+2 ≤ s from
    ⟨a-2,by have := h.width; omega,by have := h.length; have := h.width; omega⟩
  subst a
  obtain ⟨x,y,r,j,g,hu,_,hm,he⟩ := normal_long (t := g₀) (s := s) ha hr'
  obtain ⟨hr,hj⟩ := exponents h ha g hm he
  have hx := (g.vanish (cutoff ha)).1
  by_cases hj' : j ≤ s+(r+1)
  · refine ⟨r,j-s,⟨hr,hu,by omega,by omega⟩,x,y,(presentation_iff (by omega)).mpr
      ⟨g,hx,hm,?_⟩⟩
    rwa [show s+(j-s) = j by omega]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (by omega : r+(s+1) ≤ j)
  rw [Nat.add_assoc r (s+1)] at he
  exact ⟨r,r+1,⟨hr,hu,by omega,le_rfl⟩,x,translate h g hx hm l he⟩

abbrev BasisAt (a s : ℕ) := Frame (a+s) a (radicalDim (hilbert a s))

theorem member (B : BasisAt a s) (h : Tail a s) (c : Cell a r k) :
    law B (rule s r k) ∈ X (hilbert a s) :=
  mem _ B (valid h c) (.inl ⟨rfl,rfl⟩)

theorem exhaustive (B : BasisAt a s) (h : Tail a s)
    (β : Law (radicalDim (hilbert a s))) (hβ : β ∈ X (hilbert a s)) :
    ∃ r k, Cell a r k ∧ β ∈ lawOrbit (law B (rule s r k)) := by
  obtain ⟨A,ha,hm⟩ := (lawRealization _).2.1 _ hβ
  obtain ⟨r,k,c,w⟩ := normalized h ha
  exact ⟨r,k,c,(orbit_iff B ha (valid h c) hm).mpr w⟩

end FiniteHilbert.Binary.Long
