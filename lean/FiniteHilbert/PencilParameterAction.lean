import FiniteHilbert.PencilMovingModel
import FiniteHilbert.ProjectionDescent

/-! Entrywise conjugation on a sparse pencil is compatible with its algebra class. -/
noncomputable section
open HilbertModality FiniteHilbert.SymSq FiniteHilbert.Parameters FiniteHilbert.Descent
namespace FiniteHilbert.Segre.Four

variable (σ : ℂ ≃+* ℂ)

theorem conjugate_linearization (a b : ℂ) :
    twistProjection σ (linearization a b) = linearization (σ a) (σ b) := by
  apply hom_ext
  intro x y
  obtain ⟨x,rfl⟩ := (twist σ _).surjective x
  obtain ⟨y,rfl⟩ := (twist σ _).surjective y
  rw [← twist_mul,twistProjection_apply,twist_mul]
  change twist σ (Fin 2) (tensor (pencil (linearA a) (linearB b)) x y) =
    tensor (pencil (linearA (σ a)) (linearB (σ b))) (twist σ _ x) (twist σ _ y)
  rw [tensor_pencil,tensor_pencil]
  funext i
  fin_cases i <;> simp [twist_apply,linearA,linearB,Gram.form,map_ofNat]

theorem linearization_form {a b : ℂ} {x : Classes [1,4,2]} {k : Subfield ℂ}
    (h : law (linearization a b) ∈ orbit x) (ha : a ∈ k) (hb : b ∈ k) :
    HasForm k x := by
  apply form_of_projection h
  intro σ hσ
  rw [conjugate_linearization,hσ.1 _ ha,hσ.1 _ hb]

def moveParameter (t : Parameter) : Parameter := ⟨t.val.map σ,by
  have hs : σ TerminalQuartic.special = TerminalQuartic.special := by
    simp [TerminalQuartic.special,map_ofNat]
  intro h
  apply t.property
  apply Option.map_injective σ.injective
  simpa only [Option.map_some,hs] using h⟩

theorem parameter_fixed (t : Parameter) :
    moveParameter σ t = t ↔ σ (t.val.getD 0) = t.val.getD 0 := by
  rw [Subtype.ext_iff]
  change t.val.map σ = t.val ↔ _
  cases t.val <;> simp

open TerminalQuartic (Q)

theorem move_normal (t : Option ℂ) :
    (Q.regular (t.map σ)).a = σ (Q.regular t).a ∧
      (Q.regular (t.map σ)).b = σ (Q.regular t).b := by
  cases t with
  | none => simp [Q.regular,TerminalQuartic.normal]
  | some x =>
    by_cases h : x = 0 <;> simp [Q.regular,TerminalQuartic.normal,h]

theorem move_generic (t : Parameter) :
    twistOrder σ [1,4,2] (generic t) = generic (moveParameter σ t) := by
  have h := twistProjection_mem σ (moving_model t)
  rw [conjugate_linearization,← (move_normal σ t.val).1,← (move_normal σ t.val).2] at h
  let z : Locus [1,4,2] := ⟨_,orbit_subset _ h⟩
  exact ((eq_ofLaw_iff _ z).mpr h).trans ((eq_ofLaw_iff _ z).mpr
    (moving_model (moveParameter σ t))).symm

end FiniteHilbert.Segre.Four
