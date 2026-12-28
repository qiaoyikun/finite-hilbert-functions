import FiniteHilbert.TenIterate
import FiniteHilbert.MovingDual

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

abbrev Read (m : ℕ) := Vec m →ₗ[ℂ] Pair

def bracket (p : Read m) (x y : Vec m) := wedge (p x) (p y)

def read (B : Frame k m) (hk : 3 ≤ k) : Read m :=
  (B.coord (.inl (.inl ⟨k-1,by omega⟩))).prod (B.coord (.inl (.inr ⟨k-1,by omega⟩)))

theorem read_T (B : Frame k m) (hk : 3 ≤ k) (a : Pair) : read B hk (T B a) = a := by
  simp [read,T,V,P,Y,show 0 < k by omega,Basis.coord_apply]

theorem T_inj (B : Frame k m) (hk : 3 ≤ k) : Function.Injective (T B) :=
  Function.LeftInverse.injective (read_T B hk)

theorem T_eq_zero (B : Frame k m) (hk : 3 ≤ k) (a : Pair) : T B a = 0 ↔ a = 0 := by
  simpa only [T,V_zero] using (show T B a = T B 0 ↔ a = 0 from (T_inj B hk).eq_iff)

theorem top_bracket (B : Frame k m) (p : Read m) (a b : Pair) :
    bracket p (T B a) (T B b) = bracket p (P B k) (Y B k) * wedge a b := by
  simp [bracket,wedge,T,V]
  ring

theorem read_bracket (B : Frame k m) (hk : 3 ≤ k) :
    bracket (read B hk) (P B k) (Y B k) = 1 := by
  simpa [T,V] using (show bracket (read B hk) (T B (1,0)) (T B (0,1)) = 1 by
    rw [bracket,read_T,read_T]
    norm_num [wedge])

theorem bracket_smul (p : Read m) (a : ℂ) (x y : Vec m) :
    bracket p x (a • y) = a * bracket p x y := by
  simp [bracket,wedge]
  ring

theorem bracket_self (p : Read m) (x : Vec m) : bracket p x x = 0 := by
  simp [bracket,wedge,mul_comm]

theorem bracket_zero (p : Read m) (x : Vec m) : bracket p x 0 = 0 := by simp [bracket,wedge]

theorem poly_bracket (p : Read m) {x y : Law m → Vec m}
    (hx : PolyVector x) (hy : PolyVector y) :
    PolyOn lawCoordinates (fun w ↦ bracket p (x w) (y w)) := by
  let f := (LinearMap.fst ℂ ℂ ℂ).comp p
  let g := (LinearMap.snd ℂ ℂ ℂ).comp p
  exact ((poly_dual hx f).mul (poly_dual hy g)).sub ((poly_dual hx g).mul (poly_dual hy f))

variable {β γ : Law m} (U : Vec m ≃ₗ[ℂ] Vec m) (hU : ∀ x y, U (β x y) = γ (U x) (U y))

include hU in
theorem map_shift (x y : Vec m) (n : ℕ) :
    U (shift β x n y) = shift γ (U x) n (U y) := by
  induction n with
  | zero => simp
  | succ n ih => rw [shift_succ,hU,ih,shift_succ]

include hU in
theorem map_pow (x : Vec m) (n : ℕ) :
    U (pow β x n) = pow γ (U x) n := map_shift U hU _ _ _

omit hU in
theorem map_bracket (p : Read m) (x y : Vec m) :
    bracket p (U x) (U y) = bracket (p.comp U.toLinearMap) x y := rfl

end FiniteHilbert.Ten
