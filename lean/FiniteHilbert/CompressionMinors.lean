import FiniteHilbert.FixedRestriction
import FiniteHilbert.LawMinorMap

/-! Minor forms on a smaller space are still polynomial tests on the law coordinates. -/
noncomputable section
open HilbertModality Module LinearMap Filter
open FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Compression

variable {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {D : Projection r k}

open SymSq.Minors SymSq.Fixed

theorem Cut.inclusion (h : Cut A B) (j : ℕ) : system B j ≤ system A j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨X,Y⟩,rfl⟩
  change Minors.minor B X Y ∈ system A j
  rw [← read_minor]
  apply (read_polynomial k X Y).closure h
  rintro _ ⟨f,rfl⟩
  rw [read_minor]
  have he : Minors.minor (SymSq.pull A f LinearMap.id) X Y =
      Minors.minor A (f ∘ X) (f ∘ Y) := by
    funext z
    simp only [Minors.minor,tensor_pull,LinearMap.id_apply,Function.comp_apply]
  rw [he]
  exact Minors.mem _ _ _

end FiniteHilbert.Segre.Compression
