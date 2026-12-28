import FiniteHilbert.DefectTable

/-! The radical filtration is constant in the coefficients of the equation. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

variable {p q r : ℕ} (B : Frame) (C : Coeff)

def wt (i : Key) := size i - 1

theorem M_mem {t : ℕ} (h : t < p+q+r) (hx : p < 2 ∨ 3 < p+q+r) :
    M B p q r ∈ Words.layer B wt t := by
  by_cases hu : p+q+r ≤ 3
  · obtain ⟨h1,h2,h3⟩ := tag_ok (by omega : p < 2) (by omega : 0 < p+q+r) hu
    rw [M,if_pos hu]
    exact Words.word_mem B _ _ (by simp only [wt,size,h1,h2,h3];omega)
  rw [M_stop B (by omega)]
  exact Submodule.zero_mem _

theorem W_mem {t : ℕ} (h : t < p+q+r) :
    W B C p q r ∈ Words.layer B wt t := by
  unfold W
  split
  · exact M_mem B h (.inl (by omega))
  repeat' first | apply Submodule.add_mem | apply Submodule.smul_mem | apply M_mem <;> omega

theorem reach {t : ℕ} (h : t < p+q+r) :
    W B C p q r ∈ powerFromOne (law B C) t := by
  induction t generalizing p q r with
  | zero => exact Submodule.mem_top
  | succ t ih =>
    have hh (i j k : ℕ) (l : Key) (hl : t < i+j+k) :
        W B C (i+xp l) (j+yp l) (k+zp l) ∈ powerFromOne (law B C) (t+1) := by
      rw [← mul_W B C (by omega),comm B C]
      exact law_mul_mem (B l) (ih hl)
    rcases p with _|p
    · rcases q with _|q
      · rcases r with _|r
        · omega
        exact hh 0 0 r .z (by omega)
      exact hh 0 q r .y (by omega)
    exact hh p q r .x (by omega)

theorem powers (t : ℕ) : powerFromOne (law B C) t = Words.layer B wt t := by
  apply Words.powers
  · intro i j
    rw [law_basis]
    have h := (bounds i).2.1
    have h' := (bounds j).2.1
    unfold size at h h'
    exact W_mem B C (by unfold wt size;omega)
  intro i t ht
  rw [← W_basis B C i]
  have ha := (bounds i).2.1
  unfold wt size at ht
  unfold size at ha
  exact reach B C (by omega)

theorem mem_of_one (hc : law B C ∈ X H) (D : Coeff) : law B D ∈ X H := by
  obtain ⟨hw,_,_,hn,hr⟩ := hc
  refine ⟨hw,comm B D,assoc B D,?_,?_⟩
  · rwa [powers,← powers B C]
  intro t ht
  rw [powers,← powers B C,hr t ht]

structure Poly (D : ℂ → Coeff) : Prop where
  i : ScalarCurve (fun t ↦ (D t).i)
  j : ScalarCurve (fun t ↦ (D t).j)
  a : ScalarCurve (fun t ↦ (D t).a)
  c : ScalarCurve (fun t ↦ (D t).c)
  d : ScalarCurve (fun t ↦ (D t).d)

theorem poly {D} (h : Poly D) : PolynomialCurve (fun t ↦ law B (D t)) := by
  have hn {f : ℂ → ℂ} (hf : ScalarCurve f) : ScalarCurve (fun t ↦ -f t) := by
    simpa only [neg_one_mul] using (ScalarCurve.const (-1)).mul hf
  apply curve_on_basis B
  intro i j
  simp only [law_basis,W]
  split
  · exact VecCurve.const _
  exact ((((VecCurve.smul (hn h.i) (VecCurve.const _)).add
    (VecCurve.smul (hn h.j) (VecCurve.const _))).add
    (VecCurve.smul h.a (VecCurve.const _))).add
    (VecCurve.smul ((ScalarCurve.const _).mul h.c) (VecCurve.const _))).add
    (VecCurve.smul h.d (VecCurve.const _))

end FiniteHilbert.Eleven
