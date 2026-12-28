import FiniteHilbert.BinaryShear

/-!
# Normal forms for the F4 ladder

In U the last pure power vanishes. In V the last mixed word vanishes,
except at the split quadric, where it equals the last pure word.
-/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.Binary.Middle
open TwoStrings

abbrev H (a : ℕ) := hilbert a 1
abbrev Upper (a : ℕ) := Frame a (a+1) (radicalDim (H a))
abbrev Lower (a : ℕ) := Frame (a+1) a (radicalDim (H a))

def tip (k : ℕ) : ℂ := if k = 2 then 1 else 0

def lower (k : ℕ) : Rule := ⟨tip k,[.pure (k-1) 1]⟩

variable {a k : ℕ} {A : LocalModel} {x y : A.carrier}

theorem validU (a : ℕ) (hk : 2 ≤ k) : Valid a (a+1) (single k) :=
  valid_single le_rfl (by omega) hk

theorem validV (a : ℕ) (hk : 2 ≤ k) : Valid (a+1) a (lower k) := by
  refine ⟨by omega,.inr le_rfl,?_⟩
  simp [lower, Allowed]
  omega

theorem lower_eq (hk : 3 ≤ k) : lower k = single k := by
  simp [lower, single, tip, show k ≠ 2 by omega]

theorem lower_iff (hk : 2 ≤ k) :
    Presentation A x y (a+1) a (lower k) ↔
    Gen A x y ∧ x^(a+2) = 0 ∧ x^a*y = tip k • x^(a+1) ∧ y^2 = x^k := by
  have he : k-1+1 = k := Nat.sub_add_cancel (by omega)
  constructor
  · rintro ⟨g,h,hb,hs⟩
    exact ⟨g,h,hb,by simpa [lower,termAt,he] using hs⟩
  rintro ⟨g,h,hb,hs⟩
  exact ⟨g,h,hb,by simpa [lower,termAt,he] using hs⟩

variable (B : Upper a) (C : Lower a)

theorem memberU (hk : 2 ≤ k) : law B (single k) ∈ X (H a) :=
  mem _ B (validU a hk) (.inr ⟨rfl,rfl⟩)

theorem memberV (hk : 2 ≤ k) : law C (lower k) ∈ X (H a) :=
  mem _ C (validV a hk) (.inl ⟨rfl,rfl⟩)

theorem upper_of_stop (hk : 2 ≤ k) (g : Gen A x y) (hx : x^(a+1) = 0)
    (he : y^2 = x^k) : Presentation A x y a (a+1) (single k) :=
  (single_iff hk).mpr ⟨g,hx,by rw [hx,zero_mul],he⟩

theorem split_upper (he : y^2 = x^2) (g : Gen A x y)
    {c : ℂ} (hc : c ≠ 1) (hc' : c ≠ -1) (hm : x^a*y = c • x^(a+1)) :
    ∃ x y, Presentation A x y a (a+1) (single 2) := by
  obtain ⟨X,Y,g',hX,hY⟩ := split_cancel g he hc hc' hm
  exact ⟨X,Y,upper_of_stop le_rfl g' hX hY⟩

theorem upper_of_nonzero (ha : 2 ≤ a) (hn : maximal A^(a+2) = ⊥)
    (hk : 3 ≤ k) (he : y^2 = x^k) (g : Gen A x y)
    {c : ℂ} (hc : c ≠ 0) (hm : x^a*y = c • x^(a+1)) :
    ∃ x y, Presentation A x y a (a+1) (single k) := by
  obtain ⟨X,Y,g',hX,hY⟩ := cancel_top hn g (by omega) hk he
    ((isUnit_iff_ne_zero.mpr hc).map (algebraMap ℂ A.carrier))
    (by simpa [Algebra.smul_def] using hm)
  exact ⟨X,Y,upper_of_stop (by omega) g' hX hY⟩

theorem normal (ha : 2 ≤ a) (hA : HasHilbert A (H a)) :
    (∃ k, 2 ≤ k ∧ k ≤ a+1 ∧ ∃ x y, Presentation A x y a (a+1) (single k)) ∨
    (∃ k, 2 ≤ k ∧ k ≤ a+2 ∧ ∃ x y, Presentation A x y (a+1) a (lower k)) := by
  have hn : maximal A^(a+2) = ⊥ := cutoff hA
  have top : finrank ℂ (powerSpace A (a+1)) = 1 := by
    rw [hA.power_rank, tail_sum]
    omega
  have cap (k : ℕ) (hk : 2 ≤ k) (hw : ∃ x y, Presentation A x y a (a+1) (single k)) :
      ∃ k, 2 ≤ k ∧ k ≤ a+1 ∧ ∃ x y, Presentation A x y a (a+1) (single k) := by
    rcases le_or_gt k (a+1) with h|h
    · exact ⟨k,hk,h,hw⟩
    obtain ⟨x,y,w⟩ := hw
    obtain ⟨g,hx,_,he⟩ := (single_iff hk).mp w
    rw [pow_eq_zero_of_le h.le hx] at he
    exact ⟨a+1,by omega,le_rfl,x,y,upper_of_stop (by omega) g hx (he.trans hx.symm)⟩
  obtain ⟨x,y,k,g,hk,hu,he⟩ := TwoStrings.form hA ha
  by_cases hz : x^(a+1) = 0
  · exact .inl (cap k hk ⟨x,y,upper_of_stop hk g hz he⟩)
  obtain ⟨X,Y,hg,hY,hM⟩ := normalize_end g top (by omega) he hz
  rcases hk.eq_or_lt with rfl|hk
  · rcases hM with hM|hM
    · exact .inl (cap 2 le_rfl (split_upper hY hg zero_ne_one
        (by norm_num) (by rw [zero_smul,hM])))
    exact .inr ⟨2,le_rfl,hu,X,Y,(lower_iff le_rfl).mpr
      ⟨hg,(hg.vanish hn).1,by simpa [tip] using hM,hY⟩⟩
  rcases hM with hM|hM
  · refine .inr ⟨k,hk.le,hu,X,Y,(lower_iff hk.le).mpr ⟨hg,(hg.vanish hn).1,?_,hY⟩⟩
    simp [tip,hk.ne',hM]
  exact .inl (cap k hk.le (upper_of_nonzero ha hn hk hY hg one_ne_zero (by rw [one_smul,hM])))

end FiniteHilbert.Binary.Middle
