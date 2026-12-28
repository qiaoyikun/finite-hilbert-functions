import FiniteHilbert.MinorCovariance
import FiniteHilbert.QuadraticPerturbation

/-! Keep the width in each size, and a projective orbit only for a line.
The coordinate changes for different sizes are allowed to be unrelated. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}

variable {A B : Projection n q}

def Projective (A B : Projection n q) (k : ℕ) : Prop :=
  ∃ w : Vec q ≃ₗ[ℂ] Vec q, (system A k).map (change w).toLinearMap = system B k

def Matches (A B : Projection n q) (k : ℕ) : Prop :=
  width A k = width B k ∧ (width A k = 1 → Projective A B k)

theorem Projective.matches (h : Projective A B k) : Matches A B k := by
  refine ⟨?_,fun _ ↦ h⟩
  obtain ⟨w,hw⟩ := h
  unfold width
  rw [← hw]
  exact ((change w).submoduleMap _).finrank_eq

theorem of_tensor (h : TensorEquiv A B) (k : ℕ) : Matches A B k := by
  obtain ⟨w,hw⟩ := covariance h
  exact Projective.matches ⟨w,hw k⟩

theorem change_system (A : Projection n q) (w : Vec q ≃ₗ[ℂ] Vec q) (k : ℕ) :
    (system A k).map (change w).toLinearMap = system (pull A LinearMap.id w.toLinearMap) k := by
  unfold system
  rw [LinearMap.map_span,← Set.range_comp]
  congr 1
  apply congrArg Set.range
  funext p z
  simp [change_apply,minor,tensor_pull]

theorem Matches.align {x : Classes [1,n,q]} (h : Matches A B k)
    (hw : width A k = 1) (ha : law A ∈ orbit x) :
    ∃ T : Projection n q, law T ∈ orbit x ∧ system T k = system B k := by
  obtain ⟨w,he⟩ := h.2 hw
  exact ⟨_,lawOrbit_trans ha (pull_invertible A (f := LinearMap.id) (g := w.toLinearMap)
    Function.bijective_id w.bijective),(change_system A w k).symm.trans he⟩

end FiniteHilbert.SymSq.Minors
