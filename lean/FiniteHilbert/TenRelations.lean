import FiniteHilbert.TenVariation

/-! The four equations at the first vertex of F10. -/

noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Ten
open Variation

variable {n p q : ℕ} (B : FrameAt n)

theorem binary_agree {u : Input n} (hy : (fullChart B).Agree u ![0,2,0])
    (h : 0 < p+q) : (fullChart B).Agree u ![p,q,0] := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl|rfl|hq
    · exact pure_agree B _ _ u h
    · exact linear_agree B _ _ u _
    by_cases hs : p = 0 ∧ q = 2
    · rw [hs.1,hs.2]; exact hy
    have hw : 0 < p+(q-2)+0 := by omega
    have hr := ih (q-2) (by omega) (p := 2+p) (by omega)
    rw [← show ![2,0,0] + ![p,q-2,0] = ![2+p,q-2,0] by rw [add_three,zero_add]] at hr
    rw [← show ![0,2,0] + ![p,q-2,0] = ![p,q,0] by
      rw [add_three,zero_add,Nat.add_sub_of_le hq]]
    rw [← (fullChart B).compatible_iff (triple_ne (by decide)) (triple_ne hw) hy,full_yy]
    exact ((fullChart B).compatible_iff (triple_ne (by decide)) (triple_ne hw)
      (pure_agree B _ _ u (by decide))).mpr hr

def rate (p q r : ℕ) := vary (law B full) (word B full full_p) ![p,q,r]
def binary_eq := rate B 0 2 0 - rate B 2 0 0
def square_eq := rate B 0 0 2 - rate B (n+3) 0 0
def side_eq := (rate B 1 0 1).prod (rate B 0 1 1)
def system := (side_eq B).prod ((binary_eq B).prod (square_eq B))

theorem full_test (u : Input n) (hu : system B u = 0) :
    ∀ m, m ≠ 0 → (fullChart B).Agree u m := by
  simp only [system,side_eq,prod_apply,Pi.prod,Prod.mk_eq_zero,binary_eq,square_eq,
    sub_apply,sub_eq_zero,rate] at hu
  obtain ⟨⟨hx,hy⟩,hb,hz⟩ := hu
  have agree (p) (hp : 0 < p) :
      (fullChart B).extend u (word B full full_p ![p,0,0]) = rate B p 0 0 u :=
    pure_agree B _ _ u hp
  have hxy : (fullChart B).Agree u ![0,2,0] := by
    rw [Chart.Agree,full_yy,agree 2 (by decide),hb]
    rfl
  have hxz : (fullChart B).Agree u ![1,0,1] := by rw [Chart.Agree,word_xz,map_zero,hx]
  have hyz : (fullChart B).Agree u ![0,1,1] := by rw [Chart.Agree,full_yz,map_zero,hy]
  have hzz : (fullChart B).Agree u ![0,0,2] := by
    rw [Chart.Agree,full_zz,agree _ (by omega),hz]
    rfl
  rw [triple_forall]
  intro p q r h
  by_cases hr : 2 ≤ r
  · apply (fullChart B).agree_above (cutoff B _ full_p) (by omega) (triple_ne (by decide)) hzz
      (pure_agree B _ _ u (p := n+3) (by omega)) (by rw [degree_three]) (c := 1) _
      (triple_le (by omega) (by omega) hr)
    rw [one_smul,full_zz]
  rcases (by omega : r = 0 ∨ r = 1) with rfl|rfl
  · exact binary_agree B hxy h
  by_cases hp : 1 ≤ p
  · exact (fullChart B).agree_zero (triple_ne (by decide)) hxz (word_xz _ _ _)
      (triple_le hp (by omega) le_rfl)
  by_cases hq : 1 ≤ q
  · exact (fullChart B).agree_zero (triple_ne (by decide)) hyz (full_yz _)
      (triple_le (by omega) hq le_rfl)
  rw [show p = 0 by omega,show q = 0 by omega]
  exact (fullChart B).agree_label u (.inr ())

end FiniteHilbert.Ten
