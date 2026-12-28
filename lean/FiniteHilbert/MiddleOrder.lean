import FiniteHilbert.MiddleArcs
import FiniteHilbert.MiddleSocle
import FiniteHilbert.StringProjection
import FiniteHilbert.ShortBinary

/-!
# Excluding extra specializations in the ladder

The exponent of the quadric is detected after cutting off the last
degree, except at the last two V labels. There we use the order of a
primitive square in the original algebra.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.Binary.Middle
open TwoStrings

variable {a k l : ℕ} (B : Upper a) (C : Lower a)

theorem last_nonzero {A : LocalModel} {x y : A.carrier} (ha : 2 ≤ a)
    (hA : HasHilbert A (H a)) (g : Gen A x y) (he : y^2 = x^(a+1))
    (hm : x^a*y = 0) : x^(a+1) ∉ maximal A^(a+2) := by
  intro hx
  rw [cutoff hA,Ideal.mem_bot] at hx
  have hd := square_direction g (by omega) he
  have hz : maximal A^(a+1) = ⊥ := by
    rw [hd.powers]
    apply eq_bot_iff.mpr
    intro z hz
    obtain ⟨w,hw,rfl⟩ := Ideal.mem_span_singleton_mul.mp hz
    obtain ⟨u,v,rfl⟩ := g.write _ hw
    rw [mul_add,mul_left_comm (x^a) u,← pow_succ,hx,mul_left_comm (x^a) v,hm,
      mul_zero,mul_zero,add_zero]
    exact Submodule.zero_mem _
  have hr := hA.power_rank (a+1)
  rw [(powerSpace_bot_iff _ _).mpr hz,finrank_bot,tail_sum] at hr
  omega

theorem last_distinct (ha : 2 ≤ a) :
    law C (lower (a+1)) ∉ lawOrbit (law C (lower (a+2))) := by
  obtain ⟨A,hA,hβ⟩ := (lawRealization _).2.1 _ (memberV C (by omega : 2 ≤ a+1))
  obtain ⟨x,y,w⟩ := of_models C (validV _ (by omega : 2 ≤ a+1)) hβ
  obtain ⟨g,_,hm,he⟩ := (lower_iff (by omega : 2 ≤ a+1)).mp w
  simp only [tip,if_neg (by omega : a+1 ≠ 2),zero_smul] at hm
  intro hd
  obtain ⟨u,v,w'⟩ := (orbit_iff C hA (validV _ (by omega : 2 ≤ a+2)) hβ).mp hd
  obtain ⟨g',_,_,he'⟩ := (lower_iff (by omega : 2 ≤ a+2)).mp w'
  refine end_obstruction g (by omega) he (fun i _ hi ↦ rank_two hA (by omega))
    hm (last_nonzero ha hA g he hm) g'.right (primitive g' (rank_two hA (by omega : 0 < a))) ?_
  rw [he']
  exact Ideal.pow_mem_pow g'.left _

theorem quotient_bound {β γ : Law (radicalDim (H a))} (hd : Degenerates β γ)
    (hk : 2 ≤ k) (hl : 2 ≤ l)
    (hβ : ∀ D : Frame a a (radicalDim (Short.H a)), ∃ p, Projects β (law D (single k)) a p)
    (hγ : ∀ D : Frame a a (radicalDim (Short.H a)), ∃ p, Projects γ (law D (single l)) a p) :
    min k (a+1) ≤ l := by
  let D := (frame a a (a := a) (s := 0) rfl).some
  obtain ⟨p,hp⟩ := hβ D
  obtain ⟨q,hq⟩ := hγ D
  have h := hd.quotient hp hq
  by_contra! hn
  have hl' : l ≤ a := by omega
  have ht : law D (single k) = law D (single (min k (a+1))) := by
    rcases le_or_gt k (a+1) with h|h
    · rw [min_eq_left h]
    rw [min_eq_right h.le]
    refine law_eq D rfl ?_
    intro i
    simp only [square, single, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, value, one_smul]
    rw [P_zero D (by omega : a ≤ i+(k-1)), P_zero D (by omega : a ≤ i+(a+1-1))]
  rw [ht] at h
  exact Short.distinct D hl hn (min_le_right _ _)
    (h.antisymm (Short.down D hl hn.le))

theorem projectU (hk : 2 ≤ k) (D : Frame a a (radicalDim (Short.H a))) :
    ∃ p, Projects (law B (single k)) (law D (single k)) a p :=
  ⟨_,forget_projects B D le_rfl (by omega) (validU a hk) hk rfl⟩

theorem projectV (hk : 2 ≤ k) (D : Frame a a (radicalDim (Short.H a))) :
    ∃ p, Projects (law C (lower k)) (law D (single k)) a p :=
  ⟨_,forget_projects C D (by omega) le_rfl (validV a hk) hk rfl⟩

theorem upper_order (hk : 2 ≤ k) (hu : k ≤ a+1) (hl : 2 ≤ l) :
    Degenerates (law B (single k)) (law B (single l)) ↔ k ≤ l := by
  refine ⟨fun hd ↦ ?_,upper_down B hk⟩
  simpa only [min_eq_left hu] using quotient_bound hd hk hl (projectU B hk) (projectU B hl)

theorem cross_order (ha : 2 ≤ a) (hk : 2 ≤ k) (hu : k ≤ a+1) (hl : 2 ≤ l) :
    Degenerates (law B (single k)) (law C (lower l)) ↔ k ≤ l := by
  refine ⟨fun hd ↦ ?_,fun h ↦ (crossing B C ha hk).trans (lower_down C hk h)⟩
  simpa only [min_eq_left hu] using quotient_bound hd hk hl (projectU B hk) (projectV C hl)

theorem lower_order (ha : 2 ≤ a) (hk : 2 ≤ k) (hu : k ≤ a+2) (hl : 2 ≤ l) :
    Degenerates (law C (lower k)) (law C (lower l)) ↔ k ≤ l := by
  refine ⟨fun hd ↦ ?_,lower_down C hk⟩
  have hh := quotient_bound hd hk hl (projectV C hk) (projectV C hl)
  by_contra! hn
  obtain rfl : k = a+2 := by omega
  obtain rfl : l = a+1 := by omega
  exact last_distinct C ha (hd.antisymm (lower_down C hl (by omega)))

end FiniteHilbert.Binary.Middle
