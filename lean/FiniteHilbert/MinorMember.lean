import FiniteHilbert.MinorRegular

/-! Read off the common regular chart from the determinant system. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.SingularPencil
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem regular_at (A : Projection n 2) (l : Dual ℂ (Vec 2)) :
    Regular (tensor A) l ↔ determinant A l ≠ 0 := by
  rw [determinant_eq,Ne,read_det]
  constructor
  · rintro h ⟨x,hx,hz⟩
    exact hx (h.1 ((LinearMap.ext hz).trans (map_zero _).symm))
  intro h
  have hi : Function.Injective (member (tensor A) l) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hne
    exact h ⟨x,hne,fun y ↦ DFunLike.congr_fun hx y⟩
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

theorem regular_member (A : Projection n 2) (l : Dual ℂ (Vec 2)) :
    Regular (tensor A) l ↔ ∃ F ∈ system A n, F l ≠ 0 := by
  rw [regular_at,det_span]
  refine ⟨fun h ↦ ⟨_,Submodule.mem_span_singleton_self _,h⟩,?_⟩
  rintro ⟨F,hF,hz⟩ he
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hF
  exact hz (by simp [he])

theorem normalize (hs : ¬ Singular A) :
    ∃ w : Vec 2 ≃ₗ[ℂ] Vec 2, Regular (tensor (pull A LinearMap.id w.toLinearMap)) first := by
  unfold Singular AllSingular at hs
  push_neg at hs
  obtain ⟨a,b,hn,hi⟩ := hs
  obtain ⟨w,hw⟩ := Segre.complete_row hn
  refine ⟨w,?_⟩
  let P := pull A LinearMap.id w.toLinearMap
  have he : member (tensor P) first = a • row₀ A + b • row₁ A := by
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    rw [member_apply,tensor_pull]
    exact hw (tensor A u v)
  have hj : Function.Injective (member (tensor P) first) := by
    rw [he,injective_iff_map_eq_zero]
    exact fun u hu ↦ by_contra fun h ↦ hi u h hu
  exact ⟨hj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hj⟩

end FiniteHilbert.SymSq.Minors
