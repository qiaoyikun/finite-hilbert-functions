import FiniteHilbert.TenSide
import FiniteHilbert.TenBracket

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

/-- A polynomial square completion in degree i. The expression works
even on a singular choice of generators since it has no denominators. -/
def adjust (k i : ℕ) (β : Law m) (p : Read m) (x v : Vec m) :=
  bracket p (pow β x k) (shift β x (k-1) v) • v -
    ((2:ℂ)⁻¹ * bracket p (pow β x k) (shift β x (k-i-1) (β v v))) • pow β x i

def clean (k : ℕ) (β : Law m) (p : Read m) (x y : Vec m) : ℕ → Vec m
  | 0 => y
  | j+1 => adjust k (j+1) β p x (clean k β p x y j)

theorem poly_clean (k : ℕ) (p : Read m) {x y : Law m → Vec m}
    (hx : PolyVector x) (hy : PolyVector y) (n : ℕ) :
    PolyVector (fun w ↦ clean k w p (x w) (y w) n) := by
  induction n with
  | zero => exact hy
  | succ i ih =>
    simp only [clean,adjust]
    exact (PolyVector.smul (poly_bracket p (poly_pow hx _) (poly_shift hx ih _)) ih).sub
      (PolyVector.smul ((PolyOn.const _ _).mul (poly_bracket p (poly_pow hx _)
        (poly_shift hx (ih.mul ih) _))) (poly_pow hx _))

theorem map_clean {β γ : Law m} (U : Vec m ≃ₗ[ℂ] Vec m)
    (hU : ∀ x y, U (β x y) = γ (U x) (U y)) (k : ℕ) (p : Read m)
    (x y : Vec m) (n : ℕ) :
    U (clean k β (p.comp U.toLinearMap) x y n) = clean k γ p (U x) (U y) n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    simp only [clean,adjust,map_sub,map_smul,← map_bracket,map_pow U hU,
      map_shift U hU,hU,ih]

theorem adjust_Y (hk : 3 ≤ k) (hD : Valid k D) (hi : i+1 ≤ D.p) :
    adjust k i μ (read B hk) (P B 1) (Y B 1) = Y B 1 := by
  have hq (n : ℕ) (hn : k ≤ n) : bracket (read B hk) (P B k) (P B n) = 0 := by
    rcases hn.eq_or_lt with rfl|hl
    · exact bracket_self _ _
    rw [P_zero B hl,bracket_zero]
  have hsum (p : Read m) (a b c : Vec m) :
      bracket p a (b+c) = bracket p a b + bracket p a c := by simp [bracket,wedge];ring
  rw [adjust,pow_P B D (by omega),shift_Y B D (by omega),
    show 1+(k-1) = k by omega,read_bracket,one_smul,yy B D hD.1 (by omega) (by omega),
    square,map_add,map_smul,map_smul,shift_P B D (by omega),shift_P B D (by omega),
    hsum,bracket_smul,bracket_smul,hq _ (by omega),hq _ (by omega)]
  simp

theorem clean_Y_eq (hk : 3 ≤ k) (hD : Valid k D) (hn : n+1 ≤ D.p) :
    clean k μ (read B hk) (P B 1) (Y B 1) n = Y B 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [clean,ih (by omega),adjust_Y hk hD hn]

theorem iter_first (a b : Pair) (n : ℕ) : (iterate 0 a n b).1 = a.1^n * b.1 := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate,star,ih,pow_succ'];ring

theorem iter_side (a : Pair) (b : ℂ) (n : ℕ) :
    iterate 0 a n (0,b) = (0,a.1^n*b) := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate,star,ih,pow_succ',mul_assoc]

theorem iter_wedge (a b c : Pair) (n : ℕ) :
    wedge (iterate 0 a n b) (iterate 0 a n c) = (a.1^2)^n * wedge b c := by
  induction n with
  | zero => simp [iterate]
  | succ n ih => simp [iterate,wedge_star,ih,pow_succ',mul_assoc]

theorem iter_succ (q : ℂ) (a b : Pair) (n : ℕ) :
    iterate q a (n+1) b = iterate q a n (star q a b) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate,ih];rfl

theorem top_shift (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hi : 0 < i) (hij : i ≤ k)
    {a b : Pair} (hx : Lead B 1 x a) (hy : Lead B i y b) :
    shift μ x (k-i) y = T B (iterate D.quad a (k-i) b) := by
  have hh := Lead.shift hk hp hi hx hy (k-i)
  rw [Nat.add_sub_of_le hij] at hh
  exact hh.top hk

theorem clean_cancel (B : Frame k m) (a d u v : ℂ)
    (hy : y - a • P B i ∈ Clean B (i+1))
    (hx : x - d • P B i ∈ Clean B (i+1)) (h : u*a = v*d) :
    u • y - v • x ∈ Clean B (i+1) := by
  have hh := Submodule.sub_mem _ (Submodule.smul_mem _ u hy) (Submodule.smul_mem _ v hx)
  rwa [smul_sub,smul_sub,smul_smul,smul_smul,h,sub_sub_sub_cancel_right] at hh

theorem clean_first (hk : 3 ≤ k) (hD : Valid k D) (hp : 3 ≤ D.p)
    (p : Read m) (x y : Vec m) : adjust k 1 μ p x y ∈ Clean B 2 := by
  obtain ⟨a,ha⟩ := lead B x
  obtain ⟨b,hb⟩ := lead B y
  have hq : D.quad = 0 := by simp [Data.quad,show D.p ≠ 2 by omega]
  have hv := top_shift hk hD.1 (by decide) (by omega) ha hb
  have hu := top_shift hk hD.1 (by decide) (by omega) ha ha
  have hw := top_shift hk hD.1 (by decide) (by omega) ha (Lead.mul D hk hD.1 (by decide) hb hb)
  unfold adjust
  change _ - _ • x ∈ _
  apply clean_cancel B b.1 a.1 _ _ (clean_remainder _ 1 hb) (clean_remainder _ 1 ha)
  rw [pow,hu,hv,show k-1-1=k-2 by omega,hw,hq,show k-1 = k-2+1 by omega,iter_succ,
    iter_succ,top_bracket,top_bracket,iter_wedge,iter_wedge]
  simp only [star,wedge]
  ring

theorem clean_next (hk : 3 ≤ k) (hD : Valid k D) (hi : 2 ≤ i) (hp : i+2 ≤ D.p)
    (p : Read m) (x : Vec m) (hy : y ∈ Clean B i) :
    adjust k i μ p x y ∈ Clean B (i+1) := by
  obtain ⟨a,ha⟩ := lead B x
  obtain ⟨r,s,h₁,h₂,h₃⟩ := clean_data hk hD hi hp hy
  have hq : D.quad = 0 := by simp [Data.quad,show D.p ≠ 2 by omega]
  have hv := top_shift hk hD.1 (by decide) (by omega) ha h₂
  have hw := top_shift hk hD.1 (by omega) (by have := hD.2.1;omega) ha h₃
  have hu := clean_remainder _ i (Lead.pow hk hD.1 ha (by omega : 0 < i))
  rw [hq,iter_first,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)] at hu
  unfold adjust
  apply clean_cancel B r (a.1^i) _ _ h₁ hu
  rw [hv,show k-i-1=k-(i+1) by omega,hw,hq,iter_side,iter_side]
  have hy' (b : ℂ) : T B (0,b) = b • Y B k := by simp [T,V]
  rw [hy',hy',bracket_smul,bracket_smul,
    show k-1=k-(i+1)+i by have := hD.2.1;omega,pow_add]
  ring

theorem clean_mem (hk : 3 ≤ k) (hD : Valid k D) (hn : n+2 ≤ D.p)
    (p : Read m) (x y : Vec m) : clean k μ p x y n ∈ Clean B (n+1) := by
  induction n with
  | zero => exact clean_one _ _
  | succ n ih =>
    rw [clean]
    by_cases h : n = 0
    · subst n
      exact clean_first hk hD hn p x y
    exact clean_next hk hD (by omega) hn p x (ih (by omega))

end FiniteHilbert.Ten
