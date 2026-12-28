import FiniteHilbert.SignedQuartic

/-!
# Elementary changes of coordinates on signed quartics
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

def Point.stretch (p : Point) (s l : ℂ) : Point :=
  ⟨⟨p.form.a*l,p.form.b*s*l,p.form.c*s^2*l,p.form.d*s^3*l,p.form.e*s^4*l⟩,
    p.sign*s^2*l⟩

theorem Point.stretch_eq (p : Point) (s l : ℂ) :
    p.change 1 0 0 s l = p.stretch s l := by
  ext <;> simp only [change,stretch,Q.change,Q.times] <;> ring

inductive Moves : Point → Point → Prop
  | refl (p) : Moves p p
  | swap (p) : Moves p p.swap
  | shear (p) (s) : Moves p (p.shear s)
  | stretch (p) {s l} (hs : s ≠ 0) (hl : l ≠ 0) : Moves p (p.stretch s l)
  | trans {p q r} : Moves p q → Moves q r → Moves p r

theorem Moves.symm (h : Moves p q) : Moves q p := by
  induction h with
  | refl p => exact .refl _
  | swap p => exact .swap _
  | shear p s =>
    have he : (p.shear s).shear (-s) = p := by
      ext <;> simp only [Point.shear,Q.shear] <;> ring
    simpa only [he] using (Moves.shear (p.shear s) (-s))
  | @stretch p s l hs hl =>
    have he : (p.stretch s l).stretch s⁻¹ l⁻¹ = p := by
      ext <;> simp only [Point.stretch] <;> field_simp <;> ring
    simpa only [he] using (Moves.stretch (p.stretch s l) (inv_ne_zero hs) (inv_ne_zero hl))
  | trans _ _ ih jh => exact .trans jh ih

theorem Moves.unit (ha : p.form.a ≠ 0) : Moves p p.unit := by
  rw [← Point.unit_eq p ha,Point.stretch_eq]
  exact .stretch _ ha (inv_ne_zero ha)

theorem Moves.reject (h : Moves p q) (hz : p.form = 0) : q.form = 0 := by
  induction h with
  | refl => exact hz
  | swap =>
    simp only [Point.swap,hz]
    rfl
  | shear =>
    simp only [Point.shear,hz]
    change Q.shear ⟨0,0,0,0,0⟩ _ = ⟨0,0,0,0,0⟩
    simp [Q.shear]
  | stretch =>
    simp only [Point.stretch,hz]
    ext <;> simp [show (0 : Q).a = 0 from rfl,show (0 : Q).b = 0 from rfl,
      show (0 : Q).c = 0 from rfl,show (0 : Q).d = 0 from rfl,show (0 : Q).e = 0 from rfl]
  | trans _ _ ih jh => exact jh (ih hz)

theorem relative (p : Point) (ha : a*d-b*c ≠ 0) (hl : l ≠ 0) :
    let q := p.change a b c d l
    ∃ z : ℂ, z ≠ 0 ∧ q.sign = z*p.sign ∧ q.form.I = z^2*p.form.I ∧
      q.form.J = z^3*p.form.J :=
  ⟨_,mul_ne_zero (pow_ne_zero 2 ha) hl,p.change_sign _ _ _ _ _,p.change_I _ _ _ _ _,
    p.change_J _ _ _ _ _⟩

theorem Moves.relative (h : Moves p q) :
    ∃ z : ℂ, z ≠ 0 ∧ q.sign = z*p.sign ∧ q.form.I = z^2*p.form.I ∧
      q.form.J = z^3*p.form.J := by
  induction h with
  | refl p => exact ⟨1,by simp⟩
  | swap p =>
    rw [← p.swap_eq]
    exact BinaryPencil.relative _ (by norm_num) one_ne_zero
  | shear p s =>
    rw [← p.shear_eq]
    exact BinaryPencil.relative _ (by simp) one_ne_zero
  | stretch p hs hl =>
    rw [← p.stretch_eq]
    exact BinaryPencil.relative _ (by simpa) hl
  | trans _ _ ih jh =>
    obtain ⟨w,hw,h₁,h₂,h₃⟩ := ih
    obtain ⟨z,hz,g₁,g₂,g₃⟩ := jh
    exact ⟨z*w,mul_ne_zero hz hw,by rw [g₁,h₁,mul_assoc],
      by rw [g₂,h₂,mul_pow,mul_assoc],by rw [g₃,h₃,mul_pow,mul_assoc]⟩

theorem Moves.valid (h : Moves p q) (hp : p.valid) : q.valid := by
  obtain ⟨z,_,hs,hi,_⟩ := h.relative
  exact ⟨fun e ↦ hp.1 (h.symm.reject e),by rw [hs,hi,hp.2]; ring⟩

end FiniteHilbert.BinaryPencil
