import FiniteHilbert.TerminalSlice

/-!
# Polynomial coordinates on the slice of a single relation

Given one normalized projection with all marks killed by the
functional, a rank-one correction gives every other projection.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {u : Marks H} {φ : Dual ℂ (W H)}

/-- The marks lie in the kernel of the functional. The quotient
projection and functional together separate all vectors. -/
structure Base (φ : Dual ℂ (W H)) (b : Entry u) : Prop where
  flat : Flat φ u
  separates : ∀ x, b.q x = 0 → liftDual φ x = 0 → x = 0

theorem base {z : W H} (hz : φ z = 1) :
    ∃ (u : Marks H) (b : Entry u), Base φ b ∧ b.point = h.line (nonzero_of_value hz) := by
  obtain ⟨u,b,hb,hu⟩ := h.line_chart hz
  refine ⟨u,b,⟨hu,?_⟩,hb⟩
  intro x hx hd
  rw [b.norm.2,hb,h.line_mem] at hx
  obtain ⟨c,rfl⟩ := hx
  rw [map_smul,liftDual_val,hz,smul_eq_mul,mul_one] at hd
  rw [hd,zero_smul]

variable {b : Entry u} (hb : Base φ b)

def adjust (b : Entry u) (φ : Dual ℂ (W H)) (w : W H) : QuotMap H :=
  b.q - (liftDual φ).smulRight (b.q w.val)

theorem adjust_apply (w : W H) (x : Trunc H) :
    adjust b φ w x = b.q x - liftDual φ x • b.q w.val := rfl

include hb in
theorem adjusted {w : W H} (hw : φ w = 1) :
    Normalized (h.line (nonzero_of_value hw)) u (adjust b φ w) := by
  constructor
  · intro i
    rw [adjust_apply,hb.flat i,zero_smul,sub_zero,b.norm.1]
  intro x
  rw [adjust_apply,h.line_mem]
  constructor
  · intro he
    refine ⟨liftDual φ x,Eq.symm (sub_eq_zero.mp (hb.separates _ ?_ ?_))⟩
    · rw [map_sub,map_smul]
      exact he
    rw [map_sub,map_smul,liftDual_val,hw,smul_eq_mul,mul_one,sub_self]
  rintro ⟨c,rfl⟩
  rw [map_smul,map_smul,liftDual_val,hw,smul_eq_mul,mul_one,sub_self]

def insert (hb : Base φ b) {w : W H} (hw : φ w = 1) : Entry u :=
  ⟨_,_,h.adjusted hb hw⟩

theorem insert_coords {w : W H} (hw : φ w = 1) (j : ChartIndex H) :
    chartCoords (h.insert hb hw) j =
      chartCoords b j - liftDual φ (wordValue H j.1) * b.q w.val j.2 := rfl


def quotientDual (b : Entry u) (i : QuotIndex H) : Dual ℂ (W H) :=
  (LinearMap.proj i).comp (b.q.comp (W H).subtype)

theorem polynomial_insert {Ω ι : Type} {x : Ω → ι → ℂ} {w : Ω → W H}
    (hw : ∀ t, φ (w t) = 1) (hp : ∀ L : Dual ℂ (W H), PolyOn x (fun t ↦ L (w t)))
    (j : ChartIndex H) :
    PolyOn x (fun t ↦ chartCoords (h.insert hb (hw t)) j) := by
  exact (PolyOn.const _ (chartCoords b j)).sub
    ((PolyOn.const _ (liftDual φ (wordValue H j.1))).mul (hp (quotientDual b j.2)))

end FiniteHilbert.Terminal.Shape
