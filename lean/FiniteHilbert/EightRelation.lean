import FiniteHilbert.EightSlices

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Eight

variable {e m : ℕ} (B : Frame e m) (D : Coeff)

def rhs (β : Law m) (u v : Vec m) : Vec m :=
  D.p • β u (β v v) + D.q • β u (β u v) +
  D.r • β u (β u u) + D.a • β u (β u (β u u)) +
  D.b • β u (β u (β u v)) + D.k • β u (β u (β v v)) +
  D.c • β u (β u (β u (β u u))) + D.d • β u (β u (β u (β u v))) +
  D.j • β u (β u (β u (β v v)))

def relation (β : Law m) (u v : Vec m) (D : Coeff) : Prop :=
  β v (β v v) = rhs D β u v

def center (D : Coeff) (t : ℂ) : Coeff :=
  ⟨D.p-3*t, D.q+2*D.p*t-3*t^2, D.r+D.q*t+D.p*t^2-t^3,
    D.a+D.b*t+D.k*t^2,D.b+2*D.k*t,D.k,
    D.c+D.d*t+D.j*t^2,D.d+2*D.j*t,D.j⟩

theorem recenter {E : Coeff} {u v : Vec m}
    (h : relation (law B D) u v E) (t : ℂ) : relation (law B D) u (v-t • u) (center E t) := by
  let y := v-t • u
  have he : v = y+t • u := (sub_add_cancel _ _).symm
  let β := law B D
  have h1 : β y u = β u y := comm _ _ _ _
  have h2 : β y (β u y) = β u (β y y) := by
    unfold β
    rw [← assoc,comm B D y,assoc]
  have h3 : β y (β u u) = β u (β u y) := by
    unfold β
    rw [← assoc,comm B D y,assoc,comm B D y]
  change relation β u y (center E t)
  change β v (β v v) = rhs E β u v at h
  rw [he] at h
  simp only [relation,rhs,center,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    h1,h2,h3] at h ⊢
  linear_combination (norm := module) h

theorem monic :
    relation (law B D) (M B 1 0) (M B 0 1) D := by
  rw [← low B D (by decide : 0 < 3),← low B D (by decide : 1 < 3)]
  unfold relation rhs
  simp (disch := decide) only [mul]
  exact high B D 0 0

theorem C_tangent (he : 3 ≤ e) :
    C B 1 0 (M B 1 0) = 1 ∧ C B 0 1 (M B 1 0) = 0 ∧
    C B 1 0 (M B 0 1) = 0 ∧ C B 0 1 (M B 0 1) = 1 := by
  have h : Below e 1 0 := by unfold Below;omega
  have h' : Below e 0 1 := by unfold Below;omega
  simp [C_M B h,C_M B h']

end FiniteHilbert.Eight
