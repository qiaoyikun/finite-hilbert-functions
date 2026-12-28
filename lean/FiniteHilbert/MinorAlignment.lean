import FiniteHilbert.MinorProfile

/-! A single output change for the whole sequence of systems. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q : ℕ} {A B : Projection n q}

def Simultaneous (A B : Projection n q) : Prop :=
  ∃ w : Vec q ≃ₗ[ℂ] Vec q, ∀ k, (system A k).map (change w).toLinearMap = system B k

theorem projective_eq {k : ℕ} (h : system A k = system B k) : Projective A B k := by
  refine ⟨LinearEquiv.refl ℂ _,?_⟩
  change (system A k).map LinearMap.id = _
  rwa [Submodule.map_id]

theorem Simultaneous.separate (h : Simultaneous A B) (k : ℕ) : Projective A B k := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw k⟩

theorem Simultaneous.align {x : Classes [1,n,q]} (h : Simultaneous A B)
    (ha : law A ∈ orbit x) :
    ∃ T : Projection n q, law T ∈ orbit x ∧ ∀ k, system T k = system B k := by
  obtain ⟨w,he⟩ := h
  exact ⟨_,lawOrbit_trans ha (pull_invertible A (f := LinearMap.id) (g := w.toLinearMap)
    Function.bijective_id w.bijective),fun k ↦ (change_system A w k).symm.trans (he k)⟩

end FiniteHilbert.SymSq.Minors
