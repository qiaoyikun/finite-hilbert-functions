import FiniteHilbert.MiddleRules
import FiniteHilbert.LongArcs

/-! The horizontal and vertical arrows of the F4 ladder. -/

noncomputable section
open HilbertModality HilbertModality.Binary Filter
namespace FiniteHilbert.Binary.Middle
open TwoStrings

variable {a k l : ℕ} (B : Upper a) (C : Lower a)

theorem upper_down (hk : 2 ≤ k) (hl : k ≤ l) :
    Degenerates (law B (single k)) (law B (single l)) :=
  single_down B le_rfl (by omega) (.inr ⟨rfl,rfl⟩) hk hl

def vertical (k : ℕ) (t : ℂ) : Rule := ⟨tip k+t,[.pure (k-1) 1]⟩

theorem vertical_valid (a : ℕ) (hk : 2 ≤ k) (t : ℂ) : Valid (a+1) a (vertical k t) :=
  ⟨by omega,.inr le_rfl,(validV a hk).square⟩

theorem crossing (ha : 2 ≤ a) (hk : 2 ≤ k) :
    Degenerates (law B (single k)) (law C (lower k)) := by
  have he : vertical k 0 = lower k := by simp [vertical,lower]
  rw [← he]
  refine closure_of_curve (f := fun t ↦ law C (vertical k t)) ?_ ?_ 0
  · refine curve C (L := vertical k) ((ScalarCurve.const _).add ScalarCurve.param) ?_
    intro i
    simp only [square,vertical,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value]
    exact VecCurve.const _
  have ht : ∀ᶠ t : ℂ in cofinite, t ≠ 0 := by rw [eventually_cofinite]; simp
  have hu : ∀ᶠ t : ℂ in cofinite, t ≠ -2 := by rw [eventually_cofinite]; simp
  filter_upwards [ht,hu] with t ht hu
  have hw := mem _ C (vertical_valid a hk t) (.inl ⟨rfl,rfl⟩)
  obtain ⟨A,hA,hβ⟩ := (lawRealization _).2.1 _ hw
  obtain ⟨x,y,w⟩ := of_models C (vertical_valid a hk t) hβ
  apply (orbit_iff B hA (validU a hk) hβ).mpr
  have hs : y^2 = x^k := by
    simpa [vertical,termAt,Nat.sub_add_cancel (show 1 ≤ k by omega)] using w.square
  rcases hk.eq_or_lt with rfl|hk
  · have h₁ : 1+t ≠ 1 := fun h ↦ ht (by linear_combination h)
    have h₂ : 1+t ≠ -1 := fun h ↦ hu (by linear_combination h)
    exact split_upper hs w.gen h₁ h₂ w.last
  exact upper_of_nonzero ha (cutoff hA) hk hs w.gen ht (by
    simpa [vertical,tip,hk.ne'] using w.last)

def fork (l : ℕ) (t : ℂ) : Rule := ⟨t,[.pure 1 (t^2), .pure (l-1) 1]⟩

theorem fork_valid (a : ℕ) (hl : 3 ≤ l) (t : ℂ) : Valid (a+1) a (fork l t) := by
  refine ⟨by omega,.inr le_rfl,?_⟩
  simp [fork,Allowed]
  omega

theorem fork_normal {A : LocalModel} {x y : A.carrier}
    (hn : maximal A^(a+2) = ⊥) (hl : 3 ≤ l) {t : ℂ} (ht : t ≠ 0)
    (w : Presentation A x y (a+1) a (fork l t)) :
    ∃ x y, Presentation A x y (a+1) a (lower 2) := by
  let c := algebraMap ℂ A.carrier t
  let u := c^2+x^(l-2)
  have hc : IsUnit c := (isUnit_iff_ne_zero.mpr ht).map _
  have hu : IsUnit u := by
    apply unit_of_close (A := A) (hc.pow 2)
    unfold u
    rw [sub_add_cancel_left]
    exact (maximal A).neg_mem (Ideal.pow_le_self (by omega : l-2 ≠ 0)
      (Ideal.pow_mem_pow w.gen.left _))
  have he : y^2 = u*x^2 := by
    rw [w.square]
    simp [fork,termAt,Algebra.smul_def,c,u,add_mul,← pow_add,
      Nat.sub_add_cancel (by omega : 1 ≤ l),Nat.sub_add_cancel (by omega : 2 ≤ l)]
  have hm : x^a*y = c*x^(a+1) := by simpa [fork,Algebra.smul_def,c] using w.last
  obtain ⟨d,hd⟩ := hu.exists_right_inv
  obtain ⟨r,hr,hr'⟩ := unit_root hn (isUnit_of_mul_eq_one d u (by rw [mul_comm,hd]))
  have hz : x^(l-2)*x^(a+1) = 0 := by
    rw [← pow_add]
    exact pow_eq_zero_of_le (by omega : a+2 ≤ l-2+(a+1)) w.stop
  have hq : (r*c-1)*((r*c+1)*x^(a+1)) = 0 := by
    rw [← mul_assoc,show (r*c-1)*(r*c+1) = (r*c)^2-1 by ring, mul_pow,hr']
    unfold u at hd
    linear_combination x^(a+1)*hd - d*hz
  have hs : (r*y)^2 = x^2 := by rw [mul_pow, hr', he, ← mul_assoc, mul_comm d u, hd, one_mul]
  have hp : IsUnit (r*c+1) ∨ IsUnit (-(r*c-1)) := by
    apply IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    rw [show r*c+1 + -(r*c-1) = 2 by ring]
    exact unit_two A
  rcases hp with hp|hp
  · have hp' := hp.mul_right_eq_zero.mp (show (r*c+1)*((r*c-1)*x^(a+1)) = 0 by
      rw [mul_left_comm]; exact hq)
    refine ⟨x,r*y,(lower_iff le_rfl).mpr ⟨w.gen.scale hr,w.stop,?_,hs⟩⟩
    rw [mul_left_comm, hm, show tip 2 = 1 by rfl, one_smul]
    linear_combination hp'
  have hp'' : IsUnit (r*c-1) := by simpa using hp.neg
  have hp' := hp''.mul_right_eq_zero.mp hq
  refine ⟨x,(-r)*y,(lower_iff le_rfl).mpr ⟨w.gen.scale hr.neg,w.stop,?_,by simpa using hs⟩⟩
  rw [mul_left_comm,hm,show tip 2 = 1 by rfl, one_smul]
  linear_combination -hp'

theorem lower_down (hk : 2 ≤ k) (hl : k ≤ l) :
    Degenerates (law C (lower k)) (law C (lower l)) := by
  rcases hk.eq_or_lt with rfl|hk
  · rcases hl.eq_or_lt with rfl|hl
    · exact .refl _
    refine degenerates_of_curve (f := fun t ↦ law C (fork l t)) ?_ ?_ ?_
    · refine curve C (L := fork l) ScalarCurve.param ?_
      intro i
      simp only [square,fork,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,value]
      exact (VecCurve.smul (ScalarCurve.param.pow 2) (VecCurve.const _)).add (VecCurve.const _)
    · intro t ht
      have hw := mem _ C (fork_valid a hl t) (.inl ⟨rfl,rfl⟩)
      obtain ⟨A,hA,hβ⟩ := (lawRealization _).2.1 _ hw
      obtain ⟨x,y,w⟩ := of_models C (fork_valid a hl t) hβ
      exact (orbit_iff C hA (validV _ le_rfl) hβ).mpr (fork_normal (cutoff hA) hl ht w)
    · refine law_eq C (by simp [fork,lower,tip,hl.ne']) ?_
      intro i
      simp [fork,lower,square,value]
  rw [lower_eq hk,lower_eq (hk.trans_le hl)]
  exact single_down C (by omega) le_rfl (.inl ⟨rfl,rfl⟩) hk.le hl

end FiniteHilbert.Binary.Middle
