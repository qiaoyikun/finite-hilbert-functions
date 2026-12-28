import FiniteHilbert.PresentationClosure
import FiniteHilbert.TerminalLine
import FiniteHilbert.TerminalPolynomials

/-!
# The affine slice of the projective space of single relations

Choose the marks in the kernel of a fixed linear functional. Projecting
a vector of value one onto any ideal in this chart gives its unique
representative on the same affine hyperplane.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} (h : Shape H 1)

variable {u : Marks H} {z : W H} {φ : Dual ℂ (W H)}

def liftDual (φ : Dual ℂ (W H)) : Dual ℂ (Trunc H) := φ.comp (retract (W H))

@[simp] theorem liftDual_val (φ : Dual ℂ (W H)) (z : W H) :
    liftDual φ z.val = φ z := by
  change φ (retract _ z.val) = _
  rw [retract_val]

theorem nonzero_of_value (hz : φ z = 1) : z ≠ 0 := by
  intro he
  rw [he,map_zero] at hz
  exact zero_ne_one hz

def Flat (φ : Dual ℂ (W H)) (u : Marks H) : Prop := ∀ i, liftDual φ (u i) = 0

theorem line_mem (hz : z ≠ 0) {x : Trunc H} :
    x ∈ (h.line hz).J ↔ ∃ c : ℂ, c • z.val = x := by
  constructor
  · intro hx
    let w : W H := ⟨x,(h.subspace (h.line hz).mem).1 hx⟩
    have hw : w ∈ plane (h.line hz) := hx
    rw [plane_line,Submodule.mem_span_singleton] at hw
    obtain ⟨c,hc⟩ := hw
    exact ⟨c,congrArg Subtype.val hc⟩
  rintro ⟨c,rfl⟩
  change c • z ∈ plane (h.line hz)
  rw [plane_line,Submodule.mem_span_singleton]
  exact ⟨c,rfl⟩

theorem line_chart (hz : φ z = 1) :
    ∃ (u : Marks H) (a : Entry u), a.point = h.line (nonzero_of_value hz) ∧ Flat φ u := by
  obtain ⟨u,q,hq⟩ := has_chart (h.line (nonzero_of_value hz))
  let v := fun i ↦ u i - liftDual φ (u i) • z.val
  have hn : Normalized (h.line (nonzero_of_value hz)) v q := by
    have he : q z.val = 0 := (hq.2 _).mpr ((h.line_mem _).mpr ⟨1,one_smul _ _⟩)
    refine ⟨fun i ↦ ?_,hq.2⟩
    dsimp only [v]
    rw [map_sub,map_smul,he,smul_zero,sub_zero,hq.1]
  refine ⟨v,⟨_,q,hn⟩,rfl,fun i ↦ ?_⟩
  simp [v,map_smul,hz]

theorem Flat.value (hu : Flat φ u) (b : Entry u) (z : W H) :
    φ (h.restrict b z) = φ z := by
  rw [← liftDual_val,restrict_val,residual_apply,map_sub,liftDual_val]
  simp [section_apply,map_sum,map_smul,hu _]

theorem Flat.select (hu : Flat φ u) (b : Entry u) (hz : φ z = 1) :
    h.line (nonzero_of_value ((hu.value h b z).trans hz)) = b.point :=
  h.line_of_mem _ (h.restrict_mem _ _)


/-- Polynomial tests on the normalized relation detect necessary
conditions for a specialization of unmarked algebras. -/
theorem line_test {a : Classes H} (hz : φ z = 1)
    (hle : h.point (nonzero_of_value hz) ≤ a)
    {ι : Type} (X : ι → Dual ℂ (W H)) (p : MvPolynomial ι ℂ)
    (hp : ∀ (w : W H) (hw : φ w = 1), h.point (nonzero_of_value hw) = a →
      MvPolynomial.eval (fun i ↦ X i w) p = 0) :
    MvPolynomial.eval (fun i ↦ X i z) p = 0 := by
  obtain ⟨u,b,hb,hu⟩ := h.line_chart hz
  have hl : b.point ∈ closure (fiber a) := by
    rw [hb,mem_orbit_closure]
    exact hle
  have hr : h.restrict b z = z := by
    apply h.restrict_fix
    rw [hb,plane_line]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨q,hq⟩ := PolyOn.eval (x := chartCoords (u := u))
    (y := fun c i ↦ X i (h.restrict c z)) (fun i ↦ h.polynomial_restrict (X i) z) p
  rw [← hr]
  refine (hq b).trans ?_
  apply (closure_iff_chart (fiber a) b).mp hl q
  intro c hc
  refine (hq c).symm.trans ?_
  apply hp _ ((hu.value h c z).trans hz)
  unfold point
  rw [hu.select h c hz]
  exact hc

end FiniteHilbert.Terminal.Shape
