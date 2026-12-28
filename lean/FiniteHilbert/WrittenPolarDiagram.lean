import FiniteHilbert.WrittenRegularDiagram
import FiniteHilbert.PolarPartitionCounts

/-! Transport the machine-readable rows, including the greatest key, to the polar side. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}
variable {c : RegCommand}

open SymSq

theorem RegCommand.polar_output {q : ℕ} {x : Classes [1,c.size,2]}
    {x' : Classes [1,c.size,q]} (hx : c.Source x) (h : DualPair x x') :
    c.counts = ((polarBelow x').ncard,inside (polarBelow x')) ∧
      WrittenDiagram c x' (polarBelow x') := by
  obtain ⟨f,hi,ht,hv,he,hp⟩ := written hx
  let e := (polarIso h).symm
  have hc (a b : polarBelow x') : (e b).val ⋖ (e a).val ↔ b.val ⋖ a.val :=
    below_cover.symm.trans (e.map_covBy.trans (polar_below_cover h))
  refine ⟨(counts_correct hx).trans (Prod.ext (polar_numbers h).1.symm (polar_numbers h).2.symm),
    f ∘ e,hi.comp e.injective,?_,?_,?_,?_⟩
  · intro a ha
    apply ht
    have h' := polarIso_spec h ((polarIso h).symm a)
    rw [OrderIso.apply_symm_apply,ha] at h'
    exact h'.symm.unique h.symm
  · intro p; rw [hv]; exact e.surjective.exists
  · intro p q
    rw [he]
    simp only [Function.comp_apply,← hc]
    rw [e.surjective.exists]
    simp_rw [e.surjective.exists]
  intro a b
  exact (hp _ _).trans e.le_iff_le

end FiniteHilbert.Segre.Collision
