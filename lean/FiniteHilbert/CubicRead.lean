import FiniteHilbert.CubicMinors
import FiniteHilbert.CubicFrame

/-!
# The signed quartic of every local algebra with Hilbert function (1,2,3,2)
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

def read (f : Dual ℂ A.carrier) (x y : A.carrier) : Four :=
  ⟨f (x^3),f (x^2*y),f (x*y^2),f (y^3)⟩

def Has (A : LocalModel) (p : Point) : Prop :=
  ∃ x y f g, Gen A x y ∧ Frame A f g ∧ tag (read (A := A) f x y) (read (A := A) g x y) = p

theorem Frame.detect (ha : HasHilbert A H) (h : Gen A x y) (hf : Frame A f g)
    (h₀ : bracket (f z) (f (x^3)) (g z) (g (x^3)) = 0)
    (h₁ : bracket (f z) (f (x^2*y)) (g z) (g (x^2*y)) = 0)
    (h₂ : bracket (f z) (f (x*y^2)) (g z) (g (x*y^2)) = 0)
    (h₃ : bracket (f z) (f (y^3)) (g z) (g (y^3)) = 0) : g z = 0 := by
  obtain ⟨u,hu,hu₁,hu₂⟩ := hf.onto 1 0
  have hr := cubic_ext ha h (f z • g - g z • f) (by simpa [bracket,mul_comm] using h₀)
    (by simpa [bracket,mul_comm] using h₁) (by simpa [bracket,mul_comm] using h₂)
    (by simpa [bracket,mul_comm] using h₃) u hu
  simpa [hu₁,hu₂] using hr

theorem Has.valid (ha : HasHilbert A H) (h : Has A p) : p.valid := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  let u := read (A := A) f x y
  let v := read (A := A) g x y
  refine ⟨?_,plucker _ _⟩
  change (tag u v).form ≠ 0
  intro he
  have hi := plucker u v
  rw [he] at hi
  have hz : (tag u v).sign = 0 := by
    have hh : (0 : Q).I = 0 := by simp [Q.I,show (0 : Q) = ⟨0,0,0,0,0⟩ from rfl]
    rw [hh,eq_comm] at hi
    simpa using hi
  have e01 : bracket u.x u.y v.x v.y = 0 := congrArg Q.a he
  have e02 := tag02 u v
  have e03 := tag03 u v
  have e12 := tag12 u v
  have e13 := tag13 u v
  have e23 : bracket u.z u.w v.z v.w = 0 := congrArg Q.e he
  rw [he] at e02 e03 e12 e13
  simp only [hz,show (0 : Q) = ⟨0,0,0,0,0⟩ from rfl,add_zero,sub_zero,
    mul_zero] at e02 e03 e12 e13
  have rev {a b c d : ℂ} (h : bracket a b c d = 0) : bracket b a d c = 0 := by
    simp [bracket] at h ⊢
    linear_combination -h
  have diag (a b : ℂ) : bracket a a b b = 0 := sub_self _
  obtain ⟨w,hw,_,hwg⟩ := hf.onto 0 1
  have hw' := cubic_ext ha hg g
    (hf.detect ha hg (diag _ _) e01 e02 e03)
    (hf.detect ha hg (rev e01) (diag _ _) e12 e13)
    (hf.detect ha hg (rev e02) (rev e12) (diag _ _) e23)
    (hf.detect ha hg (rev e03) (rev e13) (rev e23) (diag _ _)) w hw
  exact one_ne_zero (hwg.symm.trans hw')

theorem exists_point (ha : HasHilbert A H) : ∃ p, Has A p ∧ p.valid := by
  obtain ⟨x,y,h⟩ := generators ha
  obtain ⟨f,g,hf⟩ := exists_frame ha
  have hp : Has A (tag (read (A := A) f x y) (read (A := A) g x y)) := ⟨x,y,f,g,h,hf,rfl⟩
  exact ⟨_,hp,hp.valid ha⟩

end FiniteHilbert.BinaryPencil
