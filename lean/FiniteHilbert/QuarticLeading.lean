import FiniteHilbert.QuarticSubstitution

/-!
# Only the linear parts contribute in the fourth layer
-/

noncomputable section
open HilbertModality HilbertModality.Binary
namespace FiniteHilbert.TerminalQuartic

variable {A : LocalModel} {q : Q}
local notation "φ" => algebraMap ℂ A.carrier

structure Leading {A : LocalModel} (x u : A.carrier) : Prop where
  left : x ∈ maximal A
  right : u ∈ maximal A
  error : x-u ∈ maximal A ^ 2

variable {x y z w u v r s : A.carrier}

theorem leading (h : Gen A x y) (hu : u ∈ maximal A) :
    ∃ a b : ℂ, Leading (A := A) u (φ a*x+φ b*y) := by
  obtain ⟨p,t,rfl⟩ := h.write u hu
  obtain ⟨a,ha⟩ := A.sub_scalar_mem p
  obtain ⟨b,hb⟩ := A.sub_scalar_mem t
  refine ⟨a,b,hu,Ideal.add_mem _ (Ideal.mul_mem_left _ _ h.left)
    (Ideal.mul_mem_left _ _ h.right),?_⟩
  rw [show p*x+t*y-(φ a*x+φ b*y) = (p-φ a)*x+(t-φ b)*y by ring,sq]
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha h.left) (Ideal.mul_mem_mul hb h.right)

theorem kill_error (ha : HasHilbert A H) (hx : x ∈ maximal A ^ 2)
    (hy : y ∈ maximal A) (hz : z ∈ maximal A) (hw : w ∈ maximal A) :
    x*y*z*w = 0 := by
  have h : x*y*z*w ∈ maximal A ^ 5 := by
    rw [pow_succ,pow_succ,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hz) hw
  rwa [show maximal A ^ 5 = ⊥ from ha.2.2.1,Ideal.mem_bot] at h

theorem four_congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (hz : Leading (A := A) z r) (hw : Leading (A := A) w s) :
    x*y*z*w = u*v*r*s := by
  linear_combination kill_error ha hx.error hy.left hz.left hw.left +
    kill_error ha hy.error hx.right hz.left hw.left +
    kill_error ha hz.error hx.right hy.right hw.left +
    kill_error ha hw.error hx.right hy.right hz.right

theorem Values.congr (ha : HasHilbert A H) (hx : Leading (A := A) x u)
    (hy : Leading (A := A) y v) (h : Values (A := A) u v z q) : Values (A := A) x y z q := by
  constructor
  · rw [← h.h₀]
    simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hx hx hx hx
  · rw [← h.h₁]
    simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hx hx hx hy
  · rw [← h.h₂]
    simpa only [sq,mul_assoc] using four_congr ha hx hx hy hy
  · rw [← h.h₃]
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using four_congr ha hx hy hy hy
  rw [← h.h₄]
  simpa only [pow_succ,pow_zero,one_mul] using four_congr ha hy hy hy hy

theorem Values.evaluate (h : Values (A := A) x y z q) (ha : HasHilbert A H)
    (g : Gen A x y) (hu : u ∈ maximal A) (hv : v ∈ maximal A) :
    ∃ a b c d, Values (A := A) u v z (q.change a b c d) := by
  obtain ⟨a,b,he⟩ := leading g hu
  obtain ⟨c,d,hf⟩ := leading g hv
  exact ⟨a,b,c,d,Values.congr ha he hf (h.change _ _ _ _)⟩

end FiniteHilbert.TerminalQuartic
