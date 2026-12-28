import FiniteHilbert.LawMinorMap

/-! All minor spaces can only shrink in the closure of a fixed input orbit. -/
noncomputable section
open HilbertModality HilbertModality.Quad Module LinearMap
namespace FiniteHilbert.SymSq.Fixed

open Minors
variable {n q k : ℕ} {A B C : Projection n q}

theorem orbit_minor (A : Projection n q) (X Y : Fin k → Vec n)
    (b : Law (n+q)) (hb : b ∈ inputOrbit A) : readMinor q X Y b ∈ system A k := by
  obtain ⟨f,rfl⟩ := hb
  have he : minor (pull A f.toLinearMap LinearMap.id) X Y = minor A (f ∘ X) (f ∘ Y) := by
    funext z
    simp only [minor,tensor_pull,LinearMap.id_apply,LinearEquiv.coe_coe,Function.comp_apply]
  rw [read_minor,he]
  exact Minors.mem _ _ _

theorem Limit.inclusion (h : Limit A B) (k : ℕ) : system B k ≤ system A k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  change minor B X Y ∈ system A k
  rw [← read_minor]
  exact (read_polynomial q X Y).closure h (orbit_minor A X Y)

end FiniteHilbert.SymSq.Fixed
