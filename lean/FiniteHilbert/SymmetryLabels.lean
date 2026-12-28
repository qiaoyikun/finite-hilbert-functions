import FiniteHilbert.SymmetryModel
import FiniteHilbert.SummaryCorrect

/-!
# Order symmetries preserve the three dimension labels

Ranked diagrams with unit drops use paths from the unique minimum.
A zero-bit model is rigid. The remaining case F12 has an exceptional
bottom edge and three independent swaps above it.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Symmetry

variable {H K : HF}

open Calculator

theorem Model.rigid {P : Type*} [PartialOrder P] (m : Model P 0) : Rigid P := by
  intro e x
  have h : e = OrderIso.refl _ := m.action.symm.injective (Subsingleton.elim _ _)
  rw [h]
  rfl

theorem fixed_bottom (r : Row H) (e : Classes H ≃o Classes H) :
    e r.smallestClass = r.smallestClass := by
  refine le_antisymm ?_ (r.smallest_le _)
  simpa using e.monotone (r.smallest_le (e.symm r.smallestClass))

theorem unit_path (r : Row H) (h : r.largeCount = 0) (e : Classes H ≃o Classes H)
    (x : Classes H) : orbitDimension (e x) = orbitDimension x := by
  obtain ⟨f,n,ha,hb,hc,_⟩ := saturated (r.smallest_le x)
  have u := r.unit_iff.mpr h
  have h₁ := u.along hc
  have h₂ := u.along (f := e ∘ f) (n := n) (fun i hi ↦ e.map_covBy.mpr (hc i hi))
  simp only [Function.comp_apply,ha,hb,fixed_bottom] at h₁ h₂
  exact h₂.symm.trans h₁

theorem of_orbit {x y : Classes H} (h : orbitDimension x = orbitDimension y) :
    dimensionsOf x = dimensionsOf y := by
  have hx := class_dimensions x _ (lawOrbit_refl _)
  have hy := class_dimensions y _ (lawOrbit_refl _)
  simp only [dimensionsOf,derivations,Dimensions.mk.injEq]
  omega

theorem twelve_labels (s : ℕ) (hs : 2 ≤ s) (e : Fixed.f12.Vertex ≃o Fixed.f12.Vertex)
    (x : Fixed.f12.Vertex) :
    (Row.f12 s hs).dimension (e x) = (Row.f12 s hs).dimension x := by
  obtain ⟨b,rfl⟩ := twelve.model.action.surjective e
  have hh : ∀ b i, Twelve.pairDimension (twelve.move b i) = Twelve.pairDimension i :=
    by decide +kernel
  exact congrArg (2*s + ·) (hh b x.idx)

theorem labels (r : Row H) (e : Classes H ≃o Classes H) (x : Classes H) :
    dimensionsOf (e x) = dimensionsOf x := by
  by_cases hz : rank r.orderShape = 0
  · have m := model r
    rw [hz] at m
    rw [m.rigid e x]
  by_cases hu : r.largeCount = 0
  · exact of_orbit (unit_path r hu e x)
  cases r <;> simp only [Row.largeCount,Row.orderShape,rank] at hu hz <;> try contradiction
  rename_i s hs
  let r := Row.f12 s hs
  obtain ⟨v,rfl⟩ := r.iso.surjective x
  let g := (conjugate r.iso).symm e
  have he : r.iso (g v) = e (r.iso v) := r.iso.apply_symm_apply _
  rw [← he,← r.dimensions,← r.dimensions]
  exact congrArg (dimensionData _) (twelve_labels s hs g v)

end FiniteHilbert.Symmetry
