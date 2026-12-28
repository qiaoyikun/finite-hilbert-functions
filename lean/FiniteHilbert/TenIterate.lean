import FiniteHilbert.TenLeading
import FiniteHilbert.PolySums

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten


variable {k m i j n : ℕ} {B : Frame k m} {D : Data}
local notation "μ" => law B D

/-- Multiplication by x, iterated n times. -/
def shift (β : Law m) (x : Vec m) (n : ℕ) : EndVec m := (β x)^n
def pow (β : Law m) (x : Vec m) (i : ℕ) := shift β x (i-1) x

variable {x y : Vec m} {a b : Pair} {β : Law m}

@[simp] theorem shift_zero (β : Law m) (x y : Vec m) : shift β x 0 y = y := by
  simp [shift]

theorem shift_succ (β : Law m) (x y : Vec m) (j : ℕ) :
    shift β x (j+1) y = β x (shift β x j y) := by
  rw [shift,shift,pow_succ'];rfl

theorem shift_succ' (β : Law m) (x y : Vec m) (j : ℕ) :
    shift β x (j+1) y = shift β x j (β x y) := by
  rw [shift,shift,pow_succ];rfl

theorem shift_add (β : Law m) (x y : Vec m) (i j : ℕ) :
    shift β x (i+j) y = shift β x i (shift β x j y) := by
  rw [shift,shift,shift,pow_add];rfl

theorem shift_P (B : Frame k m) (D : Data) (hi : 0 < i) (j : ℕ) :
    shift (law B D) (P B 1) j (P B i) = P B (i+j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [shift_succ,ih,pp B D (by omega) (by omega),show 1+(i+j) = i+(j+1) by omega]

theorem shift_Y (B : Frame k m) (D : Data) (hi : 0 < i) (j : ℕ) :
    shift (law B D) (P B 1) j (Y B i) = Y B (i+j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [shift_succ,ih,py B D (by omega) (by omega),show 1+(i+j) = i+(j+1) by omega]

theorem pow_P (B : Frame k m) (D : Data) (hi : 0 < i) :
    pow (law B D) (P B 1) i = P B i := by
  rw [pow,shift_P B D (by decide),show 1+(i-1) = i by omega]

theorem shift_cut (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hi : 0 < i)
    (hy : y ∈ Cut B i) (x : Vec m) (n : ℕ) :
    shift (law B D) x n y ∈ Cut B (i+n) := by
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    rw [shift_succ]
    exact rise B D hk hp (by omega) ih _

theorem pow_mem (B : Frame k m) (D : Data) (hk : 3 ≤ k) (hp : 2 ≤ D.p)
    (x : Vec m) (hi : 0 < i) : pow (law B D) x i ∈ Cut B i := by
  have hx : x ∈ Cut B 1 := by rw [cut_one];exact Submodule.mem_top
  simpa only [show 1+(i-1)=i by omega,pow] using shift_cut hk hp (by decide : 0 < 1) hx x (i-1)

def iterate (q : ℂ) (a : Pair) : ℕ → Pair → Pair
  | 0, b => b
  | j+1, b => star q a (iterate q a j b)

theorem Lead.shift (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hi : 0 < i)
    (hx : Lead B 1 x a) (hy : Lead B i y b) (j : ℕ) :
    Lead B (i+j) (Ten.shift μ x j y) (iterate D.quad a j b) := by
  induction j with
  | zero => simpa [iterate] using hy
  | succ j ih =>
    rw [shift_succ,iterate]
    exact Lead.mul D hk hp (by omega : 0 < i+j) hx ih

theorem Lead.pow (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hx : Lead B 1 x a) (hi : 0 < i) :
    Lead B i (Ten.pow μ x i) (iterate D.quad a (i-1) a) := by
  have h := Lead.shift hk hp (by decide) hx hx (i-1)
  rwa [show 1+(i-1) = i by omega] at h

theorem poly_shift {x y : Law m → Vec m} (hx : PolyVector x) (hy : PolyVector y) (j : ℕ) :
    PolyVector (fun w ↦ shift w (x w) j (y w)) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    simp only [shift_succ]
    exact hx.mul ih

theorem poly_pow {x : Law m → Vec m} (hx : PolyVector x) (i : ℕ) :
    PolyVector (fun w ↦ pow w (x w) i) := poly_shift hx hx _

end FiniteHilbert.Ten
