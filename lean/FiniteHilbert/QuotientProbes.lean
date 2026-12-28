import FiniteHilbert.SignedForms

/-!
# Coefficients on a quotient

Use a basis of V / im B for linear functions annihilating im B.
Each kernel dimension estimate below is an injection into a tuple
of evaluations indexed by such bases.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
variable {D : Module.End ℂ W} {R : V →ₗ[ℂ] W}

variable [FiniteDimensional ℂ V]

def nullity (B : Module.End ℂ V) := finrank ℂ (LinearMap.ker B)

theorem probes (B : Module.End ℂ V) :
    ∃ v : Fin (nullity B) → V, ∀ f : Dual ℂ V, (∀ x, f (B x) = 0) →
      (∀ i, f (v i) = 0) → ∀ x, f x = 0 := by
  let U := LinearMap.range B
  have hd : finrank ℂ (V ⧸ U) = nullity B := by
    have h₁ := U.finrank_quotient_add_finrank
    have h₂ : finrank ℂ U + nullity B = finrank ℂ V := B.finrank_range_add_finrank_ker
    omega
  let b := finBasisOfFinrankEq ℂ (V ⧸ U) hd
  choose v hv using fun i ↦ U.mkQ_surjective (b i)
  refine ⟨v,fun f hf hg x ↦ ?_⟩
  have h : U ≤ LinearMap.ker f := by
    rintro _ ⟨y,rfl⟩
    exact hf y
  have he : U.liftQ f h = 0 := by
    apply b.ext
    intro i
    rw [← hv]
    exact hg i
  exact DFunLike.congr_fun he (U.mkQ x)

omit [FiniteDimensional ℂ V] in
theorem measure_le {ι : Type} [Fintype ι] {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    (F : X →ₗ[ℂ] Y) (r : X →ₗ[ℂ] (ι → ℂ))
    (h : ∀ x, F x = 0 → (∀ i, r x i = 0) → x = 0) :
    finrank ℂ X ≤ finrank ℂ Y + Fintype.card ι := by
  have hi : Function.Injective (F.prod r) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x he
    exact h x (congrArg Prod.fst he) (congrFun (congrArg Prod.snd he) ·)
  simpa only [Module.finrank_prod,Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective hi

omit [FiniteDimensional ℂ V] in
theorem evaluations {ι : Type} [Fintype ι] {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (F : solutions A s →ₗ[ℂ] Y) (v w : ι → V)
    (h : ∀ C, F C = 0 → (∀ i, C.val (v i) (w i) = 0) → C = 0) :
    size A s ≤ finrank ℂ Y + Fintype.card ι := by
  let r : solutions A s →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun C i ↦ C.val (v i) (w i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact measure_le (X := ↥(solutions A s)) (Y := Y) (ι := ι) F r h

omit [FiniteDimensional ℂ V] in
theorem solution_zero (C : solutions A s) (h : ∀ x y, C.val x y = 0) : C = 0 :=
  Subtype.ext (LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h x y)

end FiniteHilbert.Terminal.Quadrics
