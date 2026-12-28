import FiniteHilbert.RelationReduction
import FiniteHilbert.SevenNormal

/-!
# The two cubic relations at the open orbit in F7

At both endpoints the extra cubic basis word is x²y. At the top one has
y³ = x²y and xy² = x^(e-1). On differentiation, the two reductions of
x^p y identify its consistency test with that for x^(p+e-4)y. This
strictly increases the degree for all e ≥ 5, including the short row.
-/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Seven
open Variation Spine

variable {s p q : ℕ} (B : FrameAt s) (D : Data)

def words (h : W B D 2 1 = R B) : Chart (law B D) (two (W B D)) B := by
  let x (i : Key (s+5)) := if i = .inr .r then 2 else xp i
  let y (i : Key (s+5)) := if i = .inr .r then 1 else yp i
  refine pairChart B _ _ x y (comm B D) (assoc B D (by omega)) (mul B D (by omega)) ?_ ?_
  · intro i
    by_cases hi : i = .inr .r
    · simp [x,y,hi]
    simpa only [x,y,if_neg hi] using pos i
  intro i
  by_cases hi : i = .inr .r
  · subst i; exact h
  simp only [x,y,if_neg hi,W_basis B D i hi]

theorem top_R : W B (rep 0) 2 1 = R B := by
  rw [W_three _ _ (by decide) (by decide)]
  simp [rep,rowO,Data.U,Data.Q]

theorem bottom_R : W B (rep 13) 2 1 = R B := by
  rw [W_three _ _ (by decide) (by decide)]
  simp [rep,rowD,Data.U,Data.Q]

theorem top_cube : W B (rep 0) 0 3 = W B (rep 0) 2 1 := by
  rw [top_R,W_three _ _ (by decide) (by decide)]
  simp [rep,rowO,Data.U,Data.Q]

theorem top_mixed : W B (rep 0) 1 2 = W B (rep 0) (s+4) 0 := by
  rw [W_pure,W_three _ _ (by decide) (by decide)]
  simp [rep,rowO,Data.U,Data.Q]

abbrev openChart := words B (rep 0) (top_R B)
abbrev closedChart := words B (rep 13) (bottom_R B)
abbrev Input (s : ℕ) := Images 2 (radicalDim (F s))

theorem last_degree (s : ℕ) : lastDegree (F s) = s+5 := by
  simp [lastDegree,F,Binary.Seven.F,block]

theorem pure_agree (u : Input s) (hs : s+5 ≠ 6) (hp : 0 < p) :
    (openChart B).Agree u ![p,0] := by
  by_cases hu : p ≤ s+5
  · have h := (openChart B).agree_label u (.inl ⟨p-1,by omega⟩)
    change (openChart B).Agree u ![p-1+1,0] at h
    rwa [Nat.sub_add_cancel hp] at h
  exact (openChart B).agree_high (mem B hs (valid_rep 0)).2.2.2.1 u
    (by rw [degree_two,last_degree]; omega)

theorem transport {i j a b : ℕ} {u : Input s}
    (hi : 0 < i+j) (ha : 0 < a+b) (he : W B (rep 0) i j = W B (rep 0) a b)
    (h₁ : (openChart B).Agree u ![i,j]) (h₂ : (openChart B).Agree u ![a,b]) (p q : ℕ) :
    (openChart B).Agree u ![i+p,j+q] ↔ (openChart B).Agree u ![a+p,b+q] := by
  by_cases hk : 0 < p+q
  · rw [← add_two,← add_two,← (openChart B).compatible_iff (pair_ne hi) (pair_ne hk) h₁,
      ← (openChart B).compatible_iff (pair_ne ha) (pair_ne hk) h₂,two_pair,two_pair,he]
  simp only [show p = 0 by omega,show q = 0 by omega,add_zero]
  exact iff_of_true h₁ h₂

theorem first_agree (u : Input s) :
    (openChart B).Agree u ![2,1] := (openChart B).agree_label u (.inr .r)

theorem agree_y (hs : s+5 ≠ 6) (u : Input s) (hy : (openChart B).Agree u ![0,3])
    (hm : (openChart B).Agree u ![1,2]) (p : ℕ) : (openChart B).Agree u ![p,1] := by
  suffices ∀ l p : ℕ, s+5 < p+l → (openChart B).Agree u ![p,1] from this (s+6) p (by omega)
  intro l
  induction l with
  | zero =>
    intro p hp
    exact (openChart B).agree_high (mem B hs (valid_rep 0)).2.2.2.1 u
      (by rw [degree_two,last_degree]; omega)
  | succ l ih =>
    intro p hp
    by_cases hl : p < 3
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl|rfl|rfl
      · exact (openChart B).agree_label u (.inr .y)
      · exact (openChart B).agree_label u (.inr .xy)
      exact first_agree B u
    have h₁ := transport B (by decide) (by decide) (top_cube B) hy (first_agree B u) (p-2) 0
    have h₂ := transport B (by decide) (by omega) (top_mixed B) hm
      (pure_agree B u hs (by omega)) (p-3) 1
    rw [add_zero,add_zero,Nat.add_sub_of_le (by omega : 2 ≤ p),zero_add] at h₁
    rw [show 1+(p-3) = p-2 by omega] at h₂
    exact h₁.mp (h₂.mpr (ih _ (by omega)))

theorem cubic_test (hs : s+5 ≠ 6) (u : Input s) (hy : (openChart B).Agree u ![0,3])
    (hm : (openChart B).Agree u ![1,2]) :
    ∀ v, v ≠ 0 → (openChart B).Agree u v := by
  rw [pair_forall]
  intro p q
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    intro hp
    rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl|rfl|rfl|hq
    · exact pure_agree B u hs hp
    · exact agree_y B hs u hy hm p
    · rcases p with _|p
      · exact (openChart B).agree_label u (.inr .yy)
      have he := transport B (by decide) (by omega) (top_mixed B) hm
        (pure_agree B u hs (by omega)) p 0
      rw [add_comm 1 p] at he
      exact he.mpr (pure_agree B u hs (by omega))
    have he := transport B (by decide) (by decide) (top_cube B) hy (first_agree B u) p (q-3)
    rw [zero_add,Nat.add_sub_of_le hq] at he
    exact he.mpr (ih _ (by omega) _ (by omega))

def cubicErrors :=
  ((openChart B).residual ![0,3]).prod ((openChart B).residual ![1,2])

theorem cubic_rank (hs : s+5 ≠ 6) :
    finrank ℂ (range (openChart B).test) = finrank ℂ (range (cubicErrors B)) := by
  apply (openChart B).rank_eq
  intro u
  change (_,_) = ((0,0) : Vec (radicalDim (F s)) × Vec (radicalDim (F s))) ↔ _
  rw [Prod.mk.injEq,Chart.residual_zero,Chart.residual_zero]
  exact ⟨fun h ↦ cubic_test B hs u h.1 h.2,fun h ↦
    ⟨h _ (pair_ne (by decide)),h _ (pair_ne (by decide))⟩⟩

end FiniteHilbert.Seven
