import FiniteHilbert.OperatorBalance
import FiniteHilbert.InvariantLoss

/-!
# Parameter loss from a bound on all eigenspaces

Choose the operator after algebraic closure of the given coefficient
field. Its eigenvalue choices cost no transcendence degree.
-/
noncomputable section
open HilbertModality Module
open FiniteHilbert.Parameters
namespace FiniteHilbert.Coordinates.Transport

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (C : Transport V ι)
variable {U W X : Submodule ℂ V}

variable {k : Subfield ℂ} {B : Set ℂ} {D : Module.End ℂ V} {R l : ℕ}

theorem choose_operator (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) (hl : 2*l ≤ R+1) :
    ∃ A : Module.End ℂ V, W.map A ≤ W ∧
      (∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ) ∧
      l ≤ finrank ℂ (LinearMap.range A) ∧ l ≤ finrank ℂ (LinearMap.ker A) := by
  let P := fun A : Module.End ℂ V ↦
    (∀ x ∈ W, A x ∈ W) ∧ ∀ σ, Fixes (fieldOf k B) ∅ σ → C.commutes A σ
  have hone : P 1 := ⟨fun _ hx ↦ hx,fun _ _ _ ↦ rfl⟩
  have hs : ∀ A, P A → ∀ t, D.HasEigenvalue t → P ((D-t • 1).comp A) := by
    intro A hA t ht
    constructor
    · intro x hx
      exact W.sub_mem (hw _ (hA.1 _ hx)) (W.smul_mem t (hA.1 _ hx))
    intro σ hσ v
    have hσ' : Fixes k B σ :=
      ⟨fun z hz ↦ hσ.1 z (base_le k B hz),fun z hz ↦ hσ.1 z (subset_fieldOf k B hz)⟩
    have hc := C.shift_commutes (h σ hσ') (hσ.1 t (C.eigen_field h ht))
    rw [LinearMap.comp_apply,hc,hA.2 σ hσ,LinearMap.comp_apply]
  obtain ⟨A,hA,hr,hker⟩ := balanced_operator hd P hone hs hl
  refine ⟨A,?_,hA.2,hr,hker⟩
  rintro _ ⟨v,hv,rfl⟩
  exact hA.1 v hv

theorem plane_parameters [Fintype ι] {r q : ℕ} (hw : ∀ x ∈ W, D x ∈ W)
    (hd : ∀ t : ℂ, finrank ℂ (D.eigenspace t) + R ≤ finrank ℂ V)
    (h : ∀ σ, Fixes k B σ → C.commutes D σ) (hl : 2*l ≤ R+1)
    (hv : finrank ℂ V = r+q) (he : finrank ℂ W = r) (hs : r ≤ q) :
    ∃ Z : Set ℂ, Z.Finite ∧ Z.ncard + l*r ≤ r*q + l^2/2 ∧
      ∀ σ, Fixes (fieldOf k B) Z σ → C.preserves σ W := by
  obtain ⟨A,ha,hc,hr,hker⟩ := C.choose_operator hw hd h hl
  obtain ⟨Z,hz,hb,hf⟩ := C.invariant_loss A ha hv he hs hr hker
  exact ⟨Z,hz,hb,fun σ hσ ↦ hf σ (hc σ (hσ.mono (Set.empty_subset _))) hσ.2⟩

end FiniteHilbert.Coordinates.Transport
