import FiniteHilbert.RegularKeyLengths
import FiniteHilbert.RegularKeyPaths
import FiniteHilbert.PolarPartitionCounts

/-! The same computed table has its class interpretation on the polar side. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

open SymSq
variable {q : ℕ} {x' : Classes [1,n,q]}

theorem KeyModel.polar (D : KeyModel x ks) (h : DualPair x x') :
    keySizes n ks = ((polarBelow x').ncard,inside (polarBelow x')) ∧
    ∃ f : polarBelow x' → RegKey, Function.Injective f ∧
      (∀ z, z ∈ ks ↔ ∃ a, z = f a) ∧
      (∀ z w, (z,w) ∈ keyArrows n ks ↔
        ∃ a b : polarBelow x', b.val ⋖ a.val ∧ z = f a ∧ w = f b) ∧
      (∀ a b, keyPath n ks (f a) (f b) ↔ b.val ≤ a.val) := by
  let e := (polarIso h).symm
  have hc (a b : polarBelow x') : (e b).val ⋖ (e a).val ↔ b.val ⋖ a.val :=
    below_cover.symm.trans (e.map_covBy.trans (polar_below_cover h))
  refine ⟨D.lengths.trans (Prod.ext (polar_numbers h).1.symm (polar_numbers h).2.symm),
    D.code ∘ e,D.inj.comp e.injective,?_,?_,?_⟩
  · intro z
    rw [D.keys]
    exact e.surjective.exists
  · intro z w
    rw [D.steps]
    simp only [Function.comp_apply,← hc]
    rw [e.surjective.exists]
    simp_rw [e.surjective.exists]
  intro a b
  rw [Function.comp_apply,Function.comp_apply,D.path]
  exact e.le_iff_le

end FiniteHilbert.Segre.Collision
