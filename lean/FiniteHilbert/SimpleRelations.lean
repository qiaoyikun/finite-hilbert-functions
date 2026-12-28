import FiniteHilbert.StringCurves
import FiniteHilbert.StringModels
import FiniteHilbert.BinaryLayers

/-!
# Specializing a monomial relation

For fixed string lengths the equations y² = x^k degenerate to y² = x^l
when k < l. The fibre parameter is the coefficient of x^k. This proves
the arrows in the three short chains except for the split end of V.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.TwoStrings

variable {a s e b k l : ℕ} {A : LocalModel} {x y : A.carrier}

def single (k : ℕ) : Rule := ⟨0,[.pure (k-1) 1]⟩

def change (k l : ℕ) (t : ℂ) : Rule := ⟨0,[.pure (k-1) t, .pure (l-1) 1]⟩

theorem valid_single (h : b ≤ e+1) (h' : e ≤ b+1) (hk : 2 ≤ k) :
    Valid e b (single k) := by
  refine ⟨h, .inl rfl, ?_⟩
  simp [single, Allowed]
  omega

theorem valid_change (h : b ≤ e+1) (h' : e ≤ b+1) (hk : 2 ≤ k) (hl : k < l) (t : ℂ) :
    Valid e b (change k l t) := by
  refine ⟨h, .inl rfl, ?_⟩
  simp [change, Allowed]
  omega

theorem single_iff (hk : 2 ≤ k) :
    Presentation A x y e b (single k) ↔
    Gen A x y ∧ x^(e+1) = 0 ∧ x^b*y = 0 ∧ y^2 = x^k := by
  constructor
  · rintro ⟨g,h,hb,hs⟩
    simp only [single, zero_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      termAt, one_smul, add_zero, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hb hs
    exact ⟨g,h,hb,hs⟩
  rintro ⟨g,h,hb,hs⟩
  exact ⟨g,h,by simpa [single] using hb,
    by simpa [single,termAt,Nat.sub_add_cancel (by omega : 1 ≤ k)] using hs⟩

theorem change_normal (hn : maximal A^(a+s+1) = ⊥) (hk : 2 ≤ k) (hl : k < l)
    {t : ℂ} (ht : t ≠ 0) (w : Presentation A x y e b (change k l t)) :
    ∃ u v, Presentation A u v e b (single k) := by
  let c := algebraMap ℂ A.carrier t
  have hu : IsUnit (c + x^(l-k)) := by
    apply unit_of_close (A := A) ((isUnit_iff_ne_zero.mpr ht).map (algebraMap ℂ A.carrier))
    change c - (c + x^(l-k)) ∈ maximal A
    rw [sub_add_cancel_left]
    exact (maximal A).neg_mem (Ideal.pow_le_self (by omega : l-k ≠ 0)
      (Ideal.pow_mem_pow w.gen.left _))
  have he : y^2 = (c+x^(l-k))*x^k := by
    rw [w.square, add_mul, ← pow_add, Nat.sub_add_cancel hl.le]
    simp [change, termAt, c, Algebra.smul_def, Nat.sub_add_cancel (by omega : 1 ≤ k),
      Nat.sub_add_cancel (by omega : 1 ≤ l)]
  obtain ⟨r,hr,hr'⟩ := unit_root hn hu
  obtain ⟨d,hd⟩ := hr.exists_right_inv
  have hud := isUnit_of_mul_eq_one d r (by rw [mul_comm,hd])
  refine ⟨x, d*y, (single_iff hk).mpr ⟨w.gen.scale hud, w.stop, ?_, ?_⟩⟩
  · rw [mul_left_comm, w.last]
    simp [change]
  rw [mul_pow, he, ← hr', ← mul_assoc, ← mul_pow, mul_comm d r, hd, one_pow, one_mul]

variable (B : Frame e b (radicalDim (hilbert a s)))

theorem single_down (hw : b ≤ e+1) (hw' : e ≤ b+1)
    (ht : e = a+s ∧ b = a ∨ b = a+s ∧ e = a)
    (hk : 2 ≤ k) (hl : k ≤ l) :
    Degenerates (law B (single k)) (law B (single l)) := by
  rcases hl.eq_or_lt with rfl | hl
  · exact Degenerates.refl _
  apply degenerates_of_curve (f := fun t ↦ law B (change k l t))
  · refine curve B (L := change k l) (ScalarCurve.const 0) ?_
    intro i
    simp only [square, change, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, value, one_smul]
    exact (VecCurve.smul ScalarCurve.param (VecCurve.const _)).add (VecCurve.const _)
  · intro t hn
    have hm := mem _ B (valid_change hw hw' hk hl t) ht
    obtain ⟨A, ha, hA⟩ := (lawRealization _).2.1 _ hm
    apply (orbit_iff B ha (valid_single hw hw' hk) hA).mpr
    obtain ⟨x,y,w⟩ := of_models B (valid_change hw hw' hk hl t) hA
    refine change_normal (a := a) (s := s) ?_ hk hl hn w
    rw [← degree a s]
    exact ha.2.2.1
  · refine law_eq B (L := change k l 0) (M := single l) rfl ?_
    intro i
    simp [square, change, single, value]

end FiniteHilbert.TwoStrings
