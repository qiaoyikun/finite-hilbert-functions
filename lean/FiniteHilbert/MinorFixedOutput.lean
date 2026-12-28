import FiniteHilbert.MinorMember
import FiniteHilbert.MinorSimilarity
import FiniteHilbert.MinorAlignment

/-! Simultaneous congruence in the original output coordinates. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem maps_of_transport {q : ℕ} {P Q : Projection n q}
    {w : Vec q ≃ₗ[ℂ] Vec q} {u v : Vec n ≃ₗ[ℂ] Vec n}
    (he : ∀ x y, w (tensor P x y) = tensor Q (u x) (v y)) (k : ℕ) :
    (system P k).map (change w).toLinearMap = system Q k := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,LinearEquiv.coe_coe,change_minor he]
    exact mem _ _ _
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  refine ⟨_,mem P (u.symm ∘ X) (v.symm ∘ Y),?_⟩
  rw [LinearEquiv.coe_coe,change_minor he]
  simp [Function.comp_def]

theorem congruent (hg : ¬ Singular B) (hs : ∀ k ≤ n, n ≤ 2*k → system A k = system B k) :
    ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) := by
  obtain ⟨w,hw⟩ := normalize hg
  let P := pull A LinearMap.id w.toLinearMap
  let Q := pull B LinearMap.id w.toLinearMap
  have he (k : ℕ) (hk : k ≤ n) (hn : n ≤ 2*k) : system P k = system Q k := by
    rw [← change_system,← change_system,hs k hk hn]
  have hp : Regular (tensor P) first := by
    rw [regular_member,he n le_rfl (by omega),← regular_member]
    exact hw
  obtain ⟨f,hf⟩ := congruent_of_similar hp hw (similar_of_upper hp hw he)
  refine ⟨f,fun x y ↦ w.injective ?_⟩
  have hx := hf x y
  rw [tensor_pull,tensor_pull] at hx
  exact hx

end FiniteHilbert.SymSq.Minors
