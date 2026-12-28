import FiniteHilbert.MinorFixedOutput

/-! Matching the upper half of the spaces by a single output change characterizes regular pencils. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem fixed_iff (hg : ¬ Singular B) (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    (∀ k ≤ n, n ≤ 2*k → (system A k).map (change w).toLinearMap = system B k) ↔
    ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, w (tensor A x y) = tensor B (f x) (f y) := by
  constructor
  · intro hs
    have he (k) (hk : k ≤ n) (hn : n ≤ 2*k) :
        system (pull A LinearMap.id w.toLinearMap) k = system B k :=
      (change_system A w k).symm.trans (hs k hk hn)
    obtain ⟨f,hf⟩ := congruent hg he
    refine ⟨f,fun x y ↦ ?_⟩
    have hx := hf x y
    rw [tensor_pull] at hx
    exact hx
  rintro ⟨f,hf⟩ k _ _
  exact maps_of_transport hf k

theorem finite_test (hg : ¬ Singular B) :
    TensorEquiv A B ↔ ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2,
      ∀ k ≤ n, n ≤ 2*k → (system A k).map (change w).toLinearMap = system B k := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := covariance h
    exact ⟨w,fun k _ _ ↦ hw k⟩
  rintro ⟨w,hw⟩
  obtain ⟨f,hf⟩ := (fixed_iff hg w).mp hw
  exact ⟨w,f,f,hf⟩

theorem simultaneous_iff (hg : ¬ Singular B) :
    Simultaneous A B ↔ TensorEquiv A B := by
  refine ⟨?_,covariance⟩
  rintro ⟨w,hw⟩
  exact (finite_test hg).mpr ⟨w,fun k _ _ ↦ hw k⟩

end FiniteHilbert.SymSq.Minors
