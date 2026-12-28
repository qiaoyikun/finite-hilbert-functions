import FiniteHilbert.Rectangular

/-!
# Restriction to the open locus of surjections

A fixed section at a limit gives a determinant that is one there.
Multiplying a polynomial by that determinant shows that restricting
to this open set does not lose the limit.
-/

noncomputable section
open HilbertModality Module MvPolynomial
namespace FiniteHilbert

variable {d e : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
  {b : Law d} {S : Set (Law d)}

theorem closure_nonzero (h : b ∈ lawClosure S) {f : Law d → ℂ}
    (hf : PolyOn lawCoordinates f) (hb : f b ≠ 0) :
    b ∈ lawClosure {z ∈ S | f z ≠ 0} := by
  obtain ⟨p,hp⟩ := hf
  apply mem_lawClosure.mpr
  intro u hu
  have hz : p * u ∈ equations S := by
    apply mem_equations.mpr
    intro z hz
    rw [eval_mul,← hp]
    by_cases he : f z = 0
    · rw [he,zero_mul]
    rw [mem_equations.mp hu _ ⟨hz,he⟩,mul_zero]
  have he := mem_lawClosure.mp h _ hz
  rw [eval_mul,← hp] at he
  exact (mul_eq_zero.mp he).resolve_left hb

theorem surjective_test (F : Law d → M →ₗ[ℂ] Vec e)
    (hf : ∀ w i, PolyOn lawCoordinates (fun z ↦ F z w i))
    (hb : Function.Surjective (F b)) :
    ∃ p : LawPoly d, eval (lawCoordinates b) p ≠ 0 ∧
      ∀ z, eval (lawCoordinates z) p ≠ 0 → Function.Surjective (F z) := by
  obtain ⟨s,hs⟩ := (F b).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hb)
  let A := fun z ↦ LinearMap.toMatrix' ((F z).comp s)
  have ha (i j) : PolyOn lawCoordinates (fun z ↦ A z i j) := by
    simp only [A,LinearMap.toMatrix'_apply,LinearMap.comp_apply]
    exact hf _ _
  have hd : (A b).det ≠ 0 := by simp [A,hs]
  obtain ⟨p,hp⟩ := PolyOn.det ha
  refine ⟨p,by rwa [← hp],?_⟩
  intro z he w
  rw [← hp] at he
  obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det (A z)).mpr (isUnit_iff_ne_zero.mpr he)) w
  rw [← Matrix.toLin'_apply] at hv
  exact ⟨s v,by simpa only [A,Matrix.toLin'_toMatrix',LinearMap.comp_apply] using hv⟩

end FiniteHilbert
