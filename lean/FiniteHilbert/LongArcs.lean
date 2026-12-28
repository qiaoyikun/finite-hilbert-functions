import FiniteHilbert.LongRules

/-! Coordinatewise specializations in the long F4 diagram. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module Filter
namespace FiniteHilbert.Binary.Long
open TwoStrings

variable {a s r k u l : ℕ} {A : LocalModel} {x y U V : A.carrier}

theorem normalize (h : Tail a s) (c : Cell a r k) (hn : maximal A^(a+s+1) = ⊥)
    (g : Gen A x y) (hm : x^a*y = 0) (hU : IsUnit U) (hV : IsUnit V)
    (he : y^2 = x^r*U*y + x^(s+k)*V) :
    ∃ x y, Presentation A x y (a+s) a (rule s r k) := by
  rcases c.width.eq_or_lt with rfl | hr
  · obtain ⟨d,hd⟩ := hV.exists_right_inv
    obtain ⟨z,hz,hz'⟩ := unit_root hn (isUnit_of_mul_eq_one d V (by rw [mul_comm,hd]))
    have hm' : x^r*(z*y) = 0 := by rw [mul_left_comm,hm,mul_zero]
    refine ⟨x,z*y,(presentation_iff c.positive).mpr ⟨g.scale hz,(g.vanish hn).1,hm',?_⟩⟩
    rw [hm', zero_add, mul_pow, hz', he, mul_right_comm (x^r) U, hm, zero_mul, zero_add]
    linear_combination x^(s+k)*hd
  have hj : 2*r < s+k := by have := h.length; have := c.positive; omega
  obtain ⟨X,Y,g',hm',he'⟩ := normalize_mixed hn g hm hU hV he hj
  exact ⟨X,Y,(presentation_iff c.positive).mpr ⟨g',(g'.vanish hn).1,hm',he'⟩⟩

def arc (s r k u l : ℕ) (t : ℂ) : Rule :=
  ⟨0,[.mixed r t, .mixed u 1, .pure (s+k-1) t, .pure (s+l-1) 1]⟩

theorem valid_arc (h : Tail a s) (c : Cell a r k) (c' : Cell a u l) (t : ℂ) :
    Valid (a+s) a (arc s r k u l t) := by
  refine ⟨by omega,.inl rfl,?_⟩
  have := c.start
  have := c.positive
  have := c'.start
  have := c'.positive
  have := h.le
  have := h.width
  simp [arc, Allowed]
  omega

theorem arc_unit (hx : x ∈ maximal A) {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ -1) (i : ℕ) :
    IsUnit (algebraMap ℂ A.carrier t+x^i) := by
  by_cases hi : i = 0
  · rw [hi,pow_zero,← map_one (algebraMap ℂ A.carrier),← map_add]
    exact (isUnit_iff_ne_zero.mpr (show t+1 ≠ 0 from mt eq_neg_of_add_eq_zero_left ht')).map _
  apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr ht).map (algebraMap ℂ A.carrier))
  rw [sub_add_cancel_left]
  exact (maximal A).neg_mem (Ideal.pow_le_self hi (Ideal.pow_mem_pow hx _))

theorem arc_normal (h : Tail a s) (c : Cell a r k) (hr : r ≤ u) (hk : k ≤ l)
    (hn : maximal A^(a+s+1) = ⊥) {t : ℂ} (ht : t ≠ 0) (ht' : t ≠ -1)
    (w : Presentation A x y (a+s) a (arc s r k u l t)) :
    ∃ x y, Presentation A x y (a+s) a (rule s r k) := by
  refine normalize h c hn w.gen (by simpa [arc] using w.last)
    (arc_unit w.gen.left ht ht' (u-r)) (arc_unit w.gen.left ht ht' (l-k)) ?_
  have := c.positive
  rw [w.square]
  simp only [arc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, termAt,
    Nat.sub_add_cancel (by omega : 1 ≤ s+k), Nat.sub_add_cancel (by omega : 1 ≤ s+l),
    one_smul, add_zero, Algebra.smul_def, map_one, mul_add, ← pow_add, show r+(u-r) = u by omega,
    show s+k+(l-k) = s+l by omega]
  ring

variable (B : BasisAt a s)

theorem arc_poly : PolynomialCurve (fun t ↦ law B (arc s r k u l t)) := by
  refine curve B (L := arc s r k u l) (ScalarCurve.const 0) ?_
  intro i
  simp only [square, arc, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, value, one_smul, TwoStrings.Y]
  exact (VecCurve.smul ScalarCurve.param (VecCurve.const _)).add
    ((VecCurve.const _).add ((VecCurve.smul ScalarCurve.param
      (VecCurve.const _)).add (VecCurve.const _)))

theorem down (h : Tail a s) (c : Cell a r k) (c' : Cell a u l) (hr : r ≤ u) (hk : k ≤ l) :
    Degenerates (law B (rule s r k)) (law B (rule s u l)) := by
  have he : law B (arc s r k u l 0) = law B (rule s u l) := by
    refine law_eq B rfl ?_
    intro i
    simp [square,arc,rule,value,TwoStrings.Y]
  rw [← he]
  refine closure_of_curve (arc_poly B) ?_ 0
  have ht : ∀ᶠ t : ℂ in cofinite, t ≠ 0 := by
    rw [eventually_cofinite]
    simp
  have ht' : ∀ᶠ t : ℂ in cofinite, t ≠ -1 := by
    rw [eventually_cofinite]
    simp
  filter_upwards [ht,ht'] with t ht ht'
  have hm := mem _ B (valid_arc h c c' t) (.inl ⟨rfl,rfl⟩)
  obtain ⟨A,ha,hA⟩ := (lawRealization _).2.1 _ hm
  obtain ⟨x,y,w⟩ := of_models B (valid_arc h c c' t) hA
  exact (orbit_iff B ha (valid h c) hA).mpr (arc_normal h c hr hk (cutoff ha) ht ht' w)

end FiniteHilbert.Binary.Long
