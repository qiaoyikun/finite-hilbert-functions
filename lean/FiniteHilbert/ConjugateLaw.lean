import HilbertModality.LawLocus

/-!
# Scalar conjugation of a radical multiplication law

Conjugation applies a field automorphism to each coefficient and
intertwines multiplication by a semilinear change of coordinates.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Parameters

attribute [local instance] RingHomInvPair.of_ringEquiv

variable {ι : Type} {d : ℕ} (σ : ℂ ≃+* ℂ)

def twist (ι : Type) : (ι → ℂ) ≃ₛₗ[(σ : ℂ →+* ℂ)] (ι → ℂ) where
  toFun x := σ ∘ x
  invFun x := σ.symm ∘ x
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' a x := funext fun i ↦ map_mul σ a (x i)
  left_inv _ := funext fun _ ↦ σ.symm_apply_apply _
  right_inv _ := funext fun _ ↦ σ.apply_symm_apply _

@[simp] theorem twist_apply (x : ι → ℂ) (i : ι) : twist σ ι x i = σ (x i) := rfl

theorem twist_basis (i : Fin d) : twist σ _ (basisVector i) = basisVector i := by
  funext j
  by_cases h : j = i
  · subst j
    simp [basisVector]
  simp [basisVector,Pi.single_eq_of_ne h]

theorem semilinear_finrank {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₛₗ[(σ : ℂ →+* ℂ)] N) :
    Module.finrank ℂ M = Module.finrank ℂ N := by
  let g := (Module.finBasis ℂ N).equivFun
  let f : M ≃ₗ[ℂ] (Fin (Module.finrank ℂ N) → ℂ) := (e.trans g).trans (twist σ _).symm
  rw [f.finrank_eq,Module.finrank_pi,Fintype.card_fin]

def conjugate (β : Law d) : Law d := lawOfCoordinates (σ ∘ lawCoordinates β)

@[simp] theorem coord_conjugate (β : Law d) :
    lawCoordinates (conjugate σ β) = σ ∘ lawCoordinates β :=
  lawCoordinates_lawOfCoordinates _

theorem sum_basis (x : Vec d) : ∑ i, x i • basisVector i = x := by
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
    (Pi.basisFun ℂ (Fin d)).sum_repr x

theorem conjugate_mul (β : Law d) (x y : Vec d) :
    conjugate σ β (twist σ _ x) (twist σ _ y) = twist σ _ (β x y) := by
  have he (i j : Fin d) :
      conjugate σ β (basisVector i) (basisVector j) = twist σ _ (β (basisVector i) (basisVector j)) :=
    funext fun l ↦ congrFun (coord_conjugate σ β) (i,j,l)
  rw [← sum_basis x,← sum_basis y]
  simp only [map_sum,map_smul,LinearEquiv.map_smulₛₗ,twist_basis,LinearMap.sum_apply,
    LinearMap.smul_apply,he]

theorem conjugate_orbit {β γ : Law d} (h : γ ∈ lawOrbit β) :
    conjugate σ γ ∈ lawOrbit (conjugate σ β) := by
  obtain ⟨f,hf⟩ := h
  let e := twist σ (Fin d)
  let g : Vec d ≃ₗ[ℂ] Vec d := (e.symm.trans f).trans e
  have hg (v : Vec d) : g (e v) = e (f v) := by
    simp only [g,LinearEquiv.trans_apply,e.symm_apply_apply]
  refine ⟨g,fun u v ↦ ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨y,rfl⟩ := e.surjective v
  rw [hg,hg,conjugate_mul,conjugate_mul,hg,hf]

theorem twist_power (β : Law d) (n : ℕ) :
    (powerFromOne β n).map (twist σ (Fin d)).toLinearMap =
      powerFromOne (conjugate σ β) n := by
  induction n with
  | zero =>
    rw [powerFromOne,powerFromOne,Submodule.map_top,LinearEquiv.range]
  | succ n ih =>
    rw [powerFromOne,powerFromOne,Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨_,⟨u,v,hv,rfl⟩,rfl⟩
      refine ⟨twist σ _ u,twist σ _ v,?_,(conjugate_mul σ β u v).symm⟩
      rw [← ih]
      exact ⟨v,hv,rfl⟩
    rintro ⟨u,v,hv,rfl⟩
    obtain ⟨x,rfl⟩ := (twist σ _).surjective u
    rw [← ih] at hv
    obtain ⟨y,hy,rfl⟩ := hv
    exact ⟨β x y,⟨_,_,hy,rfl⟩,(conjugate_mul σ β x y).symm⟩

theorem conjugate_locus {H : HF} {β : Law (radicalDim H)} (h : β ∈ X H) :
    conjugate σ β ∈ X H := by
  obtain ⟨hw,hc,ha,hz,hd⟩ := h
  refine ⟨hw,?_,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := (twist σ _).surjective x
    obtain ⟨v,rfl⟩ := (twist σ _).surjective y
    rw [conjugate_mul,conjugate_mul,hc u v]
  · intro x y z
    obtain ⟨u,rfl⟩ := (twist σ _).surjective x
    obtain ⟨v,rfl⟩ := (twist σ _).surjective y
    obtain ⟨w,rfl⟩ := (twist σ _).surjective z
    simp only [conjugate_mul,ha]
  · rw [← twist_power,hz,Submodule.map_bot]
  intro n hn
  rw [← twist_power,← hd n hn]
  exact (semilinear_finrank σ ((twist σ _).submoduleMap _)).symm

end FiniteHilbert.Parameters
