import FiniteHilbert.TenClean

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

/-- A polynomial test at each truncated degree. If the order of the
binary square is greater than r, the r-th test vanishes identically. -/
def atOrder (k r : ℕ) (β : Law m) (p : Read m) (x y : Vec m) :=
  let v := clean k β p x y (r-1)
  shift β x (k-r) (β v v)

theorem atOrder_zero (hk : 3 ≤ k) (hD : Valid k D) (hi : 2 ≤ i) (h : i < D.p)
    (p : Read m) (x y : Vec m) : atOrder k i μ p x y = 0 := by
  have hh := clean_mem (B := B) hk hD (by omega : i-1+2 ≤ D.p) p x y
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
  have hs := clean_square hk hD hi hh
  rw [min_eq_right h] at hs
  have ht := shift_cut hk hD.1 (by omega) hs x (k-i)
  rwa [cut_end B (by omega) hk,Submodule.mem_bot] at ht

theorem atOrder_self (hk : 3 ≤ k) (hD : Valid k D) :
    atOrder k D.p μ (read B hk) (P B 1) (Y B 1) = D.a • P B k := by
  have hp := hD.1
  have hu := hD.2.1
  unfold atOrder
  rw [clean_Y_eq hk hD (by omega)]
  dsimp only
  rw [yy B D hp (by decide) (by decide),square,map_add,map_smul,map_smul,
    shift_P B D (by omega),shift_P B D (by omega),P_zero B (by omega :
      1-1+(1-1)+D.p+1+(k-D.p) > k),smul_zero,add_zero,
    show 1-1+(1-1)+D.p+(k-D.p) = k by omega]

theorem layer_le {E : Data} (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates μ (law B E)) : D.p ≤ E.p := by
  by_contra! he
  let p := read B hk
  let x := P B 1
  let y := Y B 1
  have hv := poly_clean k p (PolyVector.const x) (PolyVector.const y) (E.p-1)
  have hz : atOrder k E.p (law B E) p x y = 0 := by
    apply h.vanish (poly_shift (PolyVector.const x) (hv.mul hv) _)
    rintro w ⟨U,hU⟩
    obtain ⟨u,hu⟩ := U.surjective x
    obtain ⟨v,hv⟩ := U.surjective y
    have ht := congrArg U (atOrder_zero (B := B) hk hD hE.1 he (p.comp U.toLinearMap) u v)
    unfold atOrder at ht
    simp only [map_shift U hU,hU,map_clean U hU,hu,hv,map_zero] at ht
    exact ht
  rw [show atOrder k E.p (law B E) p x y = _ from atOrder_self hk hE] at hz
  have hl : E.p < k := he.trans_le hD.2.1
  have hn : P B k ≠ 0 := by
    rw [P,dif_pos ⟨by omega,le_rfl⟩]
    exact B.ne_zero _
  exact (smul_ne_zero (hE.2.2 hl) hn) hz

end FiniteHilbert.Ten
