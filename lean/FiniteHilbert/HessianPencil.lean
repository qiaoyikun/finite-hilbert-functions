import FiniteHilbert.TernaryFrame
import FiniteHilbert.NodalMember

/-! Explicit Hessians, including the reducible forms. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

def thin (a f g : ℂ) (x : V) := a*x.1^2*x.2.2 + f*x.2.1*x.2.2^2 + g*x.2.2^3

theorem as_thin (a f g : ℂ) : thin a f g = packet 0 a 0 0 0 f g := by
  ext x; simp [thin,packet]

theorem as_weier (a b : ℂ) : weier a b = packet 0 1 0 1 0 a b := by
  ext x; simp [weier,packet]

theorem as_crossing (d g : ℂ) : crossing d g = packet 0 0 1 d 0 0 g := by
  ext x; simp [crossing,packet]

theorem hess_thin (a f g : ℂ) (x : V) :
    Hess (thin a f g) x = -a*f^2/3*x.2.2^3 := by
  rw [Hess,as_thin,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem hess_weier (a b : ℂ) (x : V) :
    Hess (weier a b) x =
      -x.1^2*x.2.1 + a*x.2.1^2*x.2.2 + 3*b*x.2.1*x.2.2^2 - a^2/3*x.2.2^3 := by
  rw [Hess,as_weier,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem hess_crossing (d g : ℂ) (x : V) :
    Hess (crossing d g) x = x.1*x.2.1*x.2.2/12 - d/4*x.2.1^3 - g/4*x.2.2^3 := by
  rw [Hess,as_crossing,jet_packet,Matrix.det_fin_three]
  simp [entries]; ring

theorem pencil_thin (a f g s : ℂ) :
    pencil (thin a f g) s = thin a f (g-s*a*f^2/3) := by
  ext x; rw [pencil,hess_thin]; unfold thin; ring

theorem pencil_weier (a b s : ℂ) :
    pencil (weier a b) s = packet (-s) 1 0 1 (s*a) (a+3*s*b) (b-s*a^2/3) := by
  ext x; rw [pencil,hess_weier]; unfold weier packet; ring

theorem pencil_crossing (d g s : ℂ) :
    pencil (crossing d g) s = packet 0 0 (1+s/12) (d-s*d/4) 0 0 (g-s*g/4) := by
  ext x; rw [pencil,hess_crossing]; unfold crossing packet; ring

end FiniteHilbert.TernaryCubic

/-!
# The Hessian of every member of the Hesse pencil

The determinant has been divided by 24 so that the two coefficients in
short Weierstrass coordinates are exactly the coefficients of the cubic.
-/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

structure Signature (F : V → ℂ) (i j : ℂ) : Prop where
  has : HasJet F
  along : ∀ s, HasJet (pencil F s)
  identity (s : ℂ) (x : V) :
    Hess (pencil F s) x =
    Hess F x - s*i*F x + s^2*(i*Hess F x-3*j*F x) +
      s^3*(i^2/3*F x+j*Hess F x)

theorem signature_thin (a f g : ℂ) : Signature (thin a f g) 0 0 := by
  constructor
  · rw [as_thin]; apply has_packet
  · intro s; rw [pencil_thin,as_thin]; apply has_packet
  intro s x
  rw [pencil_thin,hess_thin,hess_thin]
  ring

set_option maxHeartbeats 1000000 in
theorem signature_weier (a b : ℂ) : Signature (weier a b) a b := by
  constructor
  · rw [as_weier]; apply has_packet
  · intro s; rw [pencil_weier]; apply has_packet
  intro s x
  rw [pencil_weier,hess_weier,Hess,jet_packet,Matrix.det_fin_three]
  simp [entries,weier]
  ring

theorem signature_crossing (d g : ℂ) :
    Signature (crossing d g) (-1/48) (-1/864) := by
  constructor
  · rw [as_crossing]; apply has_packet
  · intro s; rw [pencil_crossing]; apply has_packet
  intro s x
  rw [pencil_crossing,hess_crossing,Hess,jet_packet,Matrix.det_fin_three]
  simp [entries,crossing]
  ring

end FiniteHilbert.TernaryCubic

/-! Finite evaluations recover the relative invariants, even on a singular cubic. -/
noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {F G : V → ℂ} {L : V ≃ₗ[ℂ] V} {c i j : ℂ}

def readI (F : V → ℂ) (x : V) : ℂ :=
  (Hess (pencil F 2) x - Hess (pencil F (-2)) x -
    8*(Hess (pencil F 1) x - Hess (pencil F (-1)) x))/12

def readJ (F : V → ℂ) (x : V) : ℂ :=
  (2*readI F x*Hess F x -
    F x*(Hess (pencil F 1) x + Hess (pencil F (-1)) x - 2*Hess F x))/6

def Values (F : V → ℂ) (i j : ℂ) : Prop :=
  ∀ x, readI F x = i*F x ∧ readJ F x = j*(F x)^2

theorem Signature.values (h : Signature F i j) : Values F i j := by
  intro x
  have he : readI F x = i*F x := by simp only [readI,h.identity]; ring
  exact ⟨he,by simp only [readJ,he,h.identity]; ring⟩

theorem Signature.transform (h : Signature F i j) (L : V ≃ₗ[ℂ] V) (c s : ℂ) (x : V) :
    Hess (pencil (translate L c F) s) x =
    c^3*(frame L).det^2 * Hess (pencil F (s*(c*(frame L).det)^2)) (L x) := by
  rw [h.has.translate_pencil,(h.along _).hess]

set_option maxHeartbeats 1000000 in
theorem Signature.read (h : Signature F i j) (L : V ≃ₗ[ℂ] V) (c : ℂ) :
    Values (translate L c F) (i*(c*(frame L).det)^4) (j*(c*(frame L).det)^6) := by
  intro x
  have he : readI (translate L c F) x = i*(c*(frame L).det)^4*translate L c F x := by
    simp only [readI,h.transform,h.identity]
    unfold translate
    ring
  refine ⟨he,?_⟩
  simp only [readJ,he,h.transform,h.identity,h.has.hess]
  unfold translate
  ring

theorem Signature.orbit (h : Signature F i j) (he : Equivalent F G) :
    ∃ r : ℂ, r ≠ 0 ∧ Values G (i*r^4) (j*r^6) := by
  obtain ⟨L,c,hc,rfl⟩ := he.translate_eq
  exact ⟨_,mul_ne_zero hc (frame_det L),h.read L c⟩

theorem Values.unique {u v : ℂ} (h : Values F i j) (h' : Values F u v) (hn : F ≠ 0) :
    i = u ∧ j = v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  exact ⟨mul_right_cancel₀ hx ((h x).1.symm.trans (h' x).1),
    mul_right_cancel₀ (pow_ne_zero 2 hx) ((h x).2.symm.trans (h' x).2)⟩

end FiniteHilbert.TernaryCubic
