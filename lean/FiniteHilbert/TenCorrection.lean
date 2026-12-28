import FiniteHilbert.TenBracket
import FiniteHilbert.TenKernel

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten

variable {k m i j n : ℕ} {B : Frame k m} {D : Data} {x y z : Vec m}
local notation "μ" => law B D

def gate (k : ℕ) (β : Law m) (p : Read m) (x y : Vec m) :=
  bracket p (pow β x k) (shift β x (k-1) y)

/-- Clear denominators when lifting a top vector back one degree by x. -/
def back (k : ℕ) (β : Law m) (p : Read m) (x y v : Vec m) :=
  bracket p v (shift β x (k-1) y) • pow β x (k-1) +
  bracket p (pow β x k) v • shift β x (k-2) y

def correct (k : ℕ) (β : Law m) (p : Read m) (x y z : Vec m) :=
  gate k β p x y • z - back k β p x y (β x z)

theorem gate_read (hk : 3 ≤ k) : gate k μ (read B hk) (P B 1) (Y B 1) = 1 := by
  rw [gate,pow_P B D (by omega),shift_Y B D (by decide),show 1+(k-1)=k by omega,read_bracket]

theorem back_read (hk : 3 ≤ k) (v : Pair) :
    back k μ (read B hk) (P B 1) (Y B 1) (T B v) = V B (k-1) v := by
  rw [back,pow_P B D (by omega),pow_P B D (by omega),shift_Y B D (by decide),
    shift_Y B D (by decide),show 1+(k-1)=k by omega,show 1+(k-2)=k-1 by omega]
  have h₁ : bracket (read B hk) (T B v) (Y B k) = v.1 := by
    simpa [T,V,wedge,read_bracket] using top_bracket B (read B hk) v (0,1)
  have h₂ : bracket (read B hk) (P B k) (T B v) = v.2 := by
    simpa [T,V,wedge,read_bracket] using top_bracket B (read B hk) (1,0) v
  rw [h₁,h₂]
  rfl

theorem correct_read (hk : 3 ≤ k) :
    correct k μ (read B hk) (P B 1) (Y B 1) (Z B) = Z B := by
  rw [correct,gate_read hk,pz]
  simp [back,bracket,wedge]

theorem J_mul (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hz : z ∈ J B) (x : Vec m) :
    μ x z ∈ Cut B k := by
  obtain ⟨c,h,hh,rfl⟩ := J_split hz
  rw [map_add,map_smul,comm B D x (Z B)]
  have hv := rise B D hk hp (by omega) hh x
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hv
  exact Submodule.add_mem _ (Submodule.smul_mem _ c (zz_lead B D hk _)) hv

theorem prev (B : Frame k m) (D : Data) (hk : 3 ≤ k) (hp : 2 ≤ D.p) (x y : Vec m) :
    shift (law B D) x (k-2) y ∈ Cut B (k-1) := by
  have h : y ∈ Cut B 1 := by rw [cut_one];exact Submodule.mem_top
  simpa only [show 1+(k-2) = k-1 by omega] using shift_cut hk hp (by decide) h x (k-2)

theorem back_mem (hk : 3 ≤ k) (hp : 2 ≤ D.p) (p : Read m) (x y v : Vec m) :
    back k μ p x y v ∈ Cut B (k-1) :=
  Submodule.add_mem _ (Submodule.smul_mem _ _ (pow_mem B D hk hp _ (by omega)))
    (Submodule.smul_mem _ _ (prev B D hk hp _ _))

theorem correct_mem (hk : 3 ≤ k) (hp : 2 ≤ D.p) (hz : z ∈ J B)
    (p : Read m) (x y : Vec m) : correct k μ p x y z ∈ J B :=
  Submodule.sub_mem _ (Submodule.smul_mem _ _ hz)
    (Submodule.mem_sup_right (back_mem hk hp _ _ _ _))

theorem prev_mul (hk : 3 ≤ k) (x y : Vec m) :
    μ x (shift μ x (k-2) y) = shift μ x (k-1) y := by
  rw [← shift_succ,show k-2+1 = k-1 by omega]

theorem prev_pow (hk : 3 ≤ k) (x : Vec m) : μ x (pow μ x (k-1)) = pow μ x k := by
  rw [pow,pow,← shift_succ,show k-1-1+1=k-1 by omega]

theorem resolve_top (hk : 3 ≤ k) (p : Read m) (hx : x ∈ Cut B k)
    (hy : y ∈ Cut B k) (hz : z ∈ Cut B k) :
    bracket p z y • x + bracket p x z • y = bracket p x y • z := by
  obtain ⟨a,rfl⟩ := top_write B hk hx
  obtain ⟨b,rfl⟩ := top_write B hk hy
  obtain ⟨c,rfl⟩ := top_write B hk hz
  rw [top_bracket,top_bracket,top_bracket]
  unfold T
  rw [← V_smul,← V_smul,← V_smul,← V_add]
  apply congrArg (V B k)
  ext <;> simp [wedge] <;> ring

theorem back_mul (hk : 3 ≤ k) (hp : 2 ≤ D.p) (p : Read m) (x y : Vec m)
    (hz : z ∈ Cut B k) : μ x (back k μ p x y z) = gate k μ p x y • z := by
  have hr := rise B D hk hp (by omega) (prev B D hk hp x y) x
  rw [prev_mul hk,Nat.sub_add_cancel (by omega : 1 ≤ k)] at hr
  rw [back,gate,map_add,map_smul,map_smul,prev_mul hk,prev_pow hk]
  exact resolve_top hk p (pow_mem B D hk hp x (by omega)) hr hz

theorem correct_mul (hk : 3 ≤ k) (hp : 2 ≤ D.p) (p : Read m) (x y : Vec m)
    (hz : z ∈ J B) : μ x (correct k μ p x y z) = 0 := by
  rw [correct,map_sub,map_smul,back_mul hk hp p x y (J_mul hk hp hz _),sub_self]


section Transport

variable {β γ : Law m} (U : Vec m ≃ₗ[ℂ] Vec m)
    (hU : ∀ x y, U (β x y) = γ (U x) (U y)) (k : ℕ) (p : Read m)
    {x y z : Law m → Vec m}

theorem poly_gate (hx : PolyVector x) (hy : PolyVector y) :
    PolyOn lawCoordinates (fun w ↦ gate k w p (x w) (y w)) :=
  poly_bracket p (poly_pow hx _) (poly_shift hx hy _)

theorem poly_back (hx : PolyVector x) (hy : PolyVector y) (hz : PolyVector z) :
    PolyVector (fun w ↦ back k w p (x w) (y w) (z w)) :=
  (PolyVector.smul (poly_bracket p hz (poly_shift hx hy _)) (poly_pow hx _)).add
    (PolyVector.smul (poly_bracket p (poly_pow hx _) hz) (poly_shift hx hy _))

theorem poly_correct (hx : PolyVector x) (hy : PolyVector y) (hz : PolyVector z) :
    PolyVector (fun w ↦ correct k w p (x w) (y w) (z w)) :=
  (PolyVector.smul (poly_gate k p hx hy) hz).sub (poly_back k p hx hy (hx.mul hz))

include hU

theorem map_gate (x y : Vec m) :
    gate k β (p.comp U.toLinearMap) x y = gate k γ p (U x) (U y) := by
  simp only [gate,← map_bracket,map_pow U hU,map_shift U hU]

theorem map_back (x y z : Vec m) :
    U (back k β (p.comp U.toLinearMap) x y z) = back k γ p (U x) (U y) (U z) := by
  simp only [back,map_add,map_smul,← map_bracket,map_pow U hU,map_shift U hU]

theorem map_correct (x y z : Vec m) :
    U (correct k β (p.comp U.toLinearMap) x y z) = correct k γ p (U x) (U y) (U z) := by
  rw [correct,correct,map_sub,map_smul,map_gate U hU,map_back U hU,hU]

end Transport

end FiniteHilbert.Ten
