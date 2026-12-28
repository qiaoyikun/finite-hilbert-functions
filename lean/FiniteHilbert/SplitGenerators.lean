import FiniteHilbert.ActiveGenerators

/-! Changing the number of inputs by a split surjection. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q m p r s : ℕ} {A : Projection n q} {B : Projection m p} {C : Projection r s}
variable {a b : Classes [1,n,q]}

theorem split_over {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] (h : finrank ℂ W ≤ finrank ℂ V) :
    ∃ (f : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V), ∀ x, f (s x) = x := by
  let Z := Vec (finrank ℂ V - finrank ℂ W)
  have he : finrank ℂ V = finrank ℂ (W × Z) := by
    rw [finrank_prod,show finrank ℂ Z = finrank ℂ V - finrank ℂ W by simp [Z,Vec]]
    omega
  let g := LinearEquiv.ofFinrankEq (R := ℂ) (M := V) (M' := W × Z) he
  refine ⟨(LinearMap.fst ℂ W Z).comp g.toLinearMap,
    g.symm.toLinearMap.comp (LinearMap.inl ℂ W Z),fun x ↦ ?_⟩
  change (g (g.symm (x,0))).1 = _
  rw [g.apply_symm_apply]

theorem surj_of_pull {f : Vec m →ₗ[ℂ] Vec n}
    (h : Function.Surjective (pull A f LinearMap.id)) : Function.Surjective A := by
  rw [← LinearMap.dualMap_injective_iff,injective_iff_map_eq_zero]
  intro l hl
  apply (LinearMap.dualMap_injective_iff.mpr h)
  rw [map_zero]
  change l.comp (pull A f LinearMap.id) = 0
  apply hom_ext
  intro x y
  rw [LinearMap.comp_apply,← tensor_apply,tensor_pull,LinearMap.id_apply]
  exact DFunLike.congr_fun hl _

structure Mutual (A : Projection n q) (B : Projection m p) : Prop where
  forward : Restricts A B
  backward : Restricts B A

theorem Mutual.symm (h : Mutual A B) : Mutual B A := ⟨h.backward,h.forward⟩

theorem Mutual.trans (h : Mutual A B) (k : Mutual B C) : Mutual A C :=
  ⟨h.forward.trans k.forward,k.backward.trans h.backward⟩

theorem pull_back (A : Projection n q) {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (h : ∀ x, f (u x) = x) : pull (pull A f LinearMap.id) u LinearMap.id = A := by
  rw [pull_comp,show f.comp u = LinearMap.id from LinearMap.ext h]
  exact pull_id A

theorem split_mutual (A : Projection n q) {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (h : ∀ x, f (u x) = x) : Mutual A (pull A f LinearMap.id) := by
  refine ⟨Restricts.of_pull _ _ _,?_⟩
  simpa only [pull_back A h] using Restricts.of_pull (pull A f LinearMap.id) u LinearMap.id

theorem split_surj {f : Vec m →ₗ[ℂ] Vec n} {u : Vec n →ₗ[ℂ] Vec m}
    (ha : Function.Surjective A) (h : ∀ x, f (u x) = x) :
    Function.Surjective (pull A f LinearMap.id) :=
  surj_of_pull (f := u) (by rwa [pull_back A h])

end FiniteHilbert.SymSq
