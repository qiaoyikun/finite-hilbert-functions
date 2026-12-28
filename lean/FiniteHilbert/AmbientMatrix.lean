import FiniteHilbert.SharpBudget

/-!
# The simultaneous estimate in ambient coordinates
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

omit [FiniteDimensional ℂ V] in
theorem stable_top (A : Module.End ℂ V) : Stable A ⊤ := fun _ _ ↦ Submodule.mem_top

def topMap (A : Module.End ℂ V) (s : Bool) :
    solutions A s →ₗ[ℂ] solutions (part (stable_top A)) s where
  toFun f :=
    ⟨(f.val.comp (⊤ : Submodule ℂ V).subtype).compl₂ (⊤ : Submodule ℂ V).subtype,
      fun x y ↦ f.property.1 x y,fun x y ↦ f.property.2 x y⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl)

omit [FiniteDimensional ℂ V] in
theorem top_injective (A : Module.End ℂ V) (s : Bool) :
    Function.Injective (topMap A s) := by
  intro f g he
  refine Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_)
  exact congrArg (fun a : solutions (part (stable_top A)) s ↦
    a.val ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩) he

variable [Fintype ι]

theorem ambient (A : Module.End ℂ V) :
    ∃ Z : Set ℂ, Z.Finite ∧ C.records A ⊤ Z ∧
      2*(Z.ncard+2*size A false) + finrank ℂ (LinearMap.range A) + overlap A ≤
        2*((finrank ℂ V)^2 + finrank ℂ V) := by
  obtain ⟨Z,hf,hr,hb⟩ := charge_symm C (stable_top A)
  refine ⟨Z,hf,hr,?_⟩
  have hu : size A false ≤ size (part (stable_top A)) false :=
    LinearMap.finrank_le_finrank_of_injective (top_injective A false)
  rw [restricted_nullity,Submodule.map_top,finrank_top] at hb
  unfold overlap
  omega

end FiniteHilbert.Terminal.Quadrics
