import FiniteHilbert.CubicRead
import FiniteHilbert.PencilMoves

/-!
# Changes of both bases
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

local notation "φ" => algebraMap ℂ A.carrier

theorem read_change (f : Dual ℂ A.carrier) (x y : A.carrier) (a b c d : ℂ) :
    read (A := A) f (φ a*x + φ b*y) (φ c*x + φ d*y) =
      (read (A := A) f x y).change a b c d := by
  have hs (l : ℂ) (v : A.carrier) : l * f v = f (φ l*v) := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  ext <;> simp only [read,Four.change,hs,← map_add] <;> congr 1 <;>
    simp only [map_add,map_mul,map_ofNat,map_pow] <;> ring

def Point.times (p : Point) (l : ℂ) : Point := ⟨p.form.times l,p.sign*l⟩

theorem Point.change_times (p : Point) (a b c d r s : ℂ) :
    (p.change a b c d r).times s = p.change a b c d (r*s) := by
  ext <;> simp [times,change,Q.times,mul_assoc]

theorem scale_tag (x y : A.carrier) (f g : Dual ℂ A.carrier) (l : ℂ) :
    tag (read (A := A) (l • f) x y) (read (A := A) g x y) =
      (tag (read (A := A) f x y) (read (A := A) g x y)).times l := by
  ext <;> simp [Point.times,Q.times,read,tag,bracket] <;> ring

theorem Has.change (h : Has A p) (a b c d l : ℂ) (hD : a*d-b*c ≠ 0) (hl : l ≠ 0)
    (hxy : ∀ x y, Gen A x y → Gen A (φ a*x + φ b*y) (φ c*x + φ d*y)) :
    Has A (p.change a b c d l) := by
  obtain ⟨x,y,f,g,hg,hf,rfl⟩ := h
  refine ⟨_,_,_,_,hxy x y hg,hf.scale (div_ne_zero hl hD),?_⟩
  rw [scale_tag,read_change,read_change,tag_change,Point.change_times,mul_div_cancel₀ _ hD]

theorem Has.moves (h : Has A p) (hm : Moves p q) : Has A q := by
  induction hm with
  | refl p => exact h
  | swap p =>
    rw [← p.swap_eq]
    apply h.change _ _ _ _ _ (by norm_num) one_ne_zero
    intro x y hg
    simpa using hg.swap
  | shear p s =>
    rw [← p.shear_eq]
    apply h.change _ _ _ _ _ (by simp) one_ne_zero
    intro x y hg
    simpa [sub_eq_add_neg] using (hg.swap.shear (-(φ s))).swap
  | @stretch p s l hs hl =>
    rw [← p.stretch_eq]
    apply h.change _ _ _ _ _ (by simpa using hs) hl
    intro x y hg
    simpa using hg.scale ((isUnit_iff_ne_zero.mpr hs).map (algebraMap ℂ A.carrier))
  | trans _ _ ih jh => exact jh (ih h)

end FiniteHilbert.BinaryPencil
