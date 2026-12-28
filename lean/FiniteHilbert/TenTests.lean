import FiniteHilbert.TenCorrection
import FiniteHilbert.TenClean

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Ten


/-- A choice of law, two coordinates on its last power, and generators.
The third generator is drawn from the moving annihilator and corrected
so that xz vanishes. -/
structure Point (m : ℕ) where
  β : Law m
  p : Read m
  x : Vec m
  y : Vec m
  z : Vec m

variable {k m : ℕ} {B : Frame k m} {D E : Data}
local notation "μ" => law B D

def base (B : Frame k m) (D : Data) (hk : 3 ≤ k) : Point m :=
  ⟨law B D,read B hk,P B 1,Y B 1,Z B⟩

def Good (B : Frame k m) (D : Data) (s : Point m) :=
  s.β = law B D ∧ s.z ∈ J B ∧ s.β s.x s.z = 0 ∧ gate k s.β s.p s.x s.y ≠ 0

structure Test (f : Point m → ℂ) : Prop where
  poly : ∀ (p : Read m) (x y : Vec m) {z : Law m → Vec m}, PolyVector z →
    PolyOn lawCoordinates (fun w ↦ f ⟨w,p,x,y,z w⟩)
  map : ∀ {β γ : Law m} (U : Vec m ≃ₗ[ℂ] Vec m),
    (∀ x y, U (β x y) = γ (U x) (U y)) → ∀ (p : Read m) (x y z : Vec m),
    f ⟨β,p.comp U.toLinearMap,x,y,z⟩ = f ⟨γ,p,U x,U y,U z⟩

structure VTest (f : Point m → Vec m) : Prop where
  poly : ∀ (p : Read m) (x y : Vec m) {z : Law m → Vec m}, PolyVector z →
    PolyVector (fun w ↦ f ⟨w,p,x,y,z w⟩)
  map : ∀ {β γ : Law m} (U : Vec m ≃ₗ[ℂ] Vec m),
    (∀ x y, U (β x y) = γ (U x) (U y)) → ∀ (p : Read m) (x y z : Vec m),
    U (f ⟨β,p.comp U.toLinearMap,x,y,z⟩) = f ⟨γ,p,U x,U y,U z⟩

variable {f g : Point m → Vec m} {a b : Point m → ℂ}

theorem VTest.x : VTest (Point.x (m := m)) :=
  ⟨fun _ x _ _ _ ↦ PolyVector.const x,fun _ _ _ _ _ _ ↦ rfl⟩

theorem VTest.y : VTest (Point.y (m := m)) :=
  ⟨fun _ _ y _ _ ↦ PolyVector.const y,fun _ _ _ _ _ _ ↦ rfl⟩

theorem VTest.z : VTest (Point.z (m := m)) :=
  ⟨fun _ _ _ _ h ↦ h,fun _ _ _ _ _ _ ↦ rfl⟩

theorem VTest.mul (hf : VTest f) (hg : VTest g) : VTest (fun s ↦ s.β (f s) (g s)) :=
  ⟨fun p x y _ hz ↦ (hf.poly p x y hz).mul (hg.poly p x y hz),by
    intro β γ U hU p x y z
    dsimp only
    rw [hU,hf.map U hU,hg.map U hU]⟩

theorem VTest.shift (hf : VTest f) (n : ℕ) :
    VTest (fun s ↦ Ten.shift s.β s.x n (f s)) :=
  ⟨fun p x y _ hz ↦ poly_shift (PolyVector.const x) (hf.poly p x y hz) n,by
    intro β γ U hU p x y z
    dsimp only
    rw [map_shift U hU,hf.map U hU]⟩

theorem VTest.back (hf : VTest f) (k : ℕ) :
    VTest (fun s ↦ Ten.back k s.β s.p s.x s.y (f s)) :=
  ⟨fun p x y _ hz ↦ poly_back k p (PolyVector.const x) (PolyVector.const y)
    (hf.poly p x y hz),by
    intro β γ U hU p x y z
    dsimp only
    rw [map_back U hU,hf.map U hU]⟩

theorem VTest.clean (k : ℕ) :
    VTest (fun s : Point m ↦ Ten.clean k s.β s.p s.x s.y (k-2)) :=
  ⟨fun p x y _ _ ↦ poly_clean k p (PolyVector.const x) (PolyVector.const y) _,
    fun U hU p x y _ ↦ map_clean U hU k p x y _⟩

theorem VTest.br (hf : VTest f) (hg : VTest g) : Test (fun s ↦ bracket s.p (f s) (g s)) :=
  ⟨fun p x y _ hz ↦ poly_bracket p (hf.poly p x y hz) (hg.poly p x y hz),by
    intro β γ U hU p x y z
    dsimp only
    rw [← map_bracket,hf.map U hU,hg.map U hU]⟩

theorem Test.mul (ha : Test a) (hb : Test b) : Test (fun s ↦ a s * b s) :=
  ⟨fun p x y _ hz ↦ (ha.poly p x y hz).mul (hb.poly p x y hz),
    fun U hU p x y z ↦ congrArg₂ (· * ·) (ha.map U hU p x y z) (hb.map U hU p x y z)⟩

theorem Test.sub (ha : Test a) (hb : Test b) : Test (fun s ↦ a s - b s) :=
  ⟨fun p x y _ hz ↦ (ha.poly p x y hz).sub (hb.poly p x y hz),
    fun U hU p x y z ↦ congrArg₂ (· - ·) (ha.map U hU p x y z) (hb.map U hU p x y z)⟩


/-- Specialization of any polynomial covariant tested on the open
set of generators where the two top words are independent. -/
theorem Test.transfer (ha : Test a) (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates μ (law B E))
    (hs : ∀ s, Good B D s → a s = 0) : a (base B E hk) = 0 := by
  let x := P B 1
  let y := Y B 1
  let p := read B hk
  obtain ⟨z,hz,ht,hu⟩ := lift_Z (B := B) hk hD hE
  have hx := PolyVector.const x
  have hy := PolyVector.const y
  have hw := (poly_gate k p hx hy).mul (ha.poly p x y (poly_correct k p hx hy hz))
  have he : gate k (law B E) p x y *
      a ⟨law B E,p,x,y,correct k (law B E) p x y (z (law B E))⟩ = 0 := by
    apply h.zero hw
    rintro w ⟨U,hU⟩
    obtain ⟨u,ru⟩ := U.surjective x
    obtain ⟨v,rv⟩ := U.surjective y
    obtain ⟨t,ht,rt⟩ := hu w U hU
    rw [← ru,← rv,← rt,← map_gate U hU,← map_correct U hU,← ha.map U hU]
    by_cases hg : gate k μ (p.comp U.toLinearMap) u v = 0
    · exact mul_eq_zero_of_left hg _
    exact mul_eq_zero_of_right _ (hs _ ⟨rfl,correct_mem hk hD.1 ht _ _ _,
      correct_mul hk hD.1 _ _ _ ht,hg⟩)
  dsimp only [p,x,y] at he
  rwa [ht,correct_read hk,gate_read hk,one_mul] at he

/-- A zero top word is tested by its two determinants. -/
theorem VTest.transfer (hf : VTest f) (hk : 3 ≤ k) (hD : Valid k D) (hE : Valid k E)
    (h : Degenerates μ (law B E))
    (hs : ∀ s, Good B D s → f s = 0) {v : Pair}
    (ht : f (base B E hk) = T B v) : v = 0 := by
  have hx := (hf.br (VTest.x.shift (k-1))).transfer hk hD hE h
    (fun s hg ↦ by rw [hs s hg];simp [bracket,wedge])
  have hy := (hf.br (VTest.y.shift (k-1))).transfer hk hD hE h
    (fun s hg ↦ by rw [hs s hg];simp [bracket,wedge])
  rw [ht] at hx hy
  change bracket (read B hk) (T B v) (pow (law B E) (P B 1) k) = 0 at hx
  change bracket (read B hk) (T B v) (Ten.shift (law B E) (P B 1) (k-1) (Y B 1)) = 0 at hy
  rw [pow_P B E (by omega)] at hx
  rw [shift_Y B E (by omega),show 1+(k-1)=k by omega] at hy
  have hx' : T B (1,0) = P B k := by simp [T,V]
  have hy' : T B (0,1) = Y B k := by simp [T,V]
  rw [← hx',top_bracket,read_bracket] at hx
  rw [← hy',top_bracket,read_bracket] at hy
  ext
  · simpa [wedge] using hy
  simpa [wedge] using hx

end FiniteHilbert.Ten
