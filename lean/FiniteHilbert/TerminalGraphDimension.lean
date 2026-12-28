import FiniteHilbert.TerminalGraphChart
import FiniteHilbert.AffineSubspace

/-!
# Each nonempty terminal chart has dimension qr

Every image in the fixed word coordinates is the translate of
the range of an explicit linear injection.
-/

noncomputable section
open HilbertModality Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal.Shape

variable {H : HF} {r : ℕ} (h : Shape H r) {u : Marks H} (a : Entry u)

theorem complement_section (y : h.Complement a) :
    y.val.val = sectionMap u (a.q y.val.val) :=
  sub_eq_zero.mp (show residual a y.val.val = 0 from
    congrArg Subtype.val (show h.restrict a y.val = 0 from y.property))

theorem variation_injective : Function.Injective (h.variation a) := by
  intro f g he
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun he z.val.val
  rw [variation_apply,variation_apply,relationPart_fix] at hz
  exact Subtype.ext (Subtype.ext ((h.complement_section a (f z)).trans
    ((congrArg (sectionMap u) hz).trans (h.complement_section a (g z)).symm)))

def chartLinear : h.Parameter a →ₗ[ℂ] ChartIndex H → ℂ where
  toFun f := coords (h.variation a f)
  map_add' f g := by
    ext j
    let z := h.relationPart a (wordValue H j.1)
    exact congrFun (map_add a.q (f z).val.val (g z).val.val) j.2
  map_smul' c f := by
    ext j
    let z := h.relationPart a (wordValue H j.1)
    exact congrFun (a.q.map_smul c (f z).val.val) j.2

theorem chartLinear_injective : Function.Injective (h.chartLinear a) := by
  intro f g he
  apply h.variation_injective a
  apply LinearMap.ext_on (wordValue_span H)
  rintro _ ⟨w,rfl⟩
  exact funext fun i ↦ congrFun he (w,i)

theorem chart_affine : Set.range (chartCoords (u := u)) =
    Set.range (fun f ↦ chartCoords a - h.chartLinear a f) := by
  ext y
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨f,rfl⟩ := h.graphEntry_onto a b
    exact ⟨f,rfl⟩
  rintro ⟨f,rfl⟩
  exact ⟨h.graphEntry a f,rfl⟩

include h a in
theorem chart_dimension :
    affineDim (Set.range (chartCoords (u := u))) = natDim (r * lastSize H) := by
  have := finiteDimensional_trunc H
  letI : AddCommGroup (h.Complement a) := (LinearMap.ker (h.restrict a)).addCommGroup
  rw [h.chart_affine a,affineDim_injective _ _ (h.chartLinear_injective a),h.parameter_dim]

end FiniteHilbert.Terminal.Shape
