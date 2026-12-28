import FiniteHilbert.MatrixBudget

/-!
# Keeping the overlap of kernel and image in the symmetric bound

Apply the sign-changing step once at the start. The alternating
estimate on the image retains its nullity as an extra term.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

def overlap (A : Module.End ℂ V) : ℕ :=
  finrank ℂ (LinearMap.range A ⊓ LinearMap.ker A : Submodule ℂ V)

theorem overlap_rank (A : Module.End ℂ V) :
    overlap A ≤ finrank ℂ (LinearMap.range A) :=
  Submodule.finrank_mono inf_le_left

theorem overlap_nullity (A : Module.End ℂ V) :
    overlap A ≤ nullity A :=
  Submodule.finrank_mono inf_le_right


theorem charge_symm [Fintype ι] (h : Stable A U) :
    ∃ Z : Set ℂ, Z.Finite ∧ C.records A U Z ∧
      2*(Z.ncard+2*size (part h) false) + finrank ℂ (U.map A) +
        nullity (part h.image) ≤ 2*((finrank ℂ U)^2+finrank ℂ U) := by
  obtain ⟨Z,hf,hr,hb⟩ := charge C h.image true
  obtain ⟨Y,hy,hg,hc⟩ := lift_zero C h hf hr
  refine ⟨Y,hy,hg,?_⟩
  have hu := h.self.self_bound false
  simp only [Bool.not_false] at hu
  have hs := triangle_count (nullity (part h))
  simp only [Budget,weight,if_true] at hb
  rw [← restricted_rank h,add_sq]
  omega

end FiniteHilbert.Terminal.Quadrics
