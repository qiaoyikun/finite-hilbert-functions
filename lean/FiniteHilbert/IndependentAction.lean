import FiniteHilbert.BinaryCoefficientField
import FiniteHilbert.IndependentCross
import FiniteHilbert.MarkSwaps
import FiniteHilbert.MarkedConjugates

/-!
# The full action of permutations of independent support points

A permutation of the list induces a field automorphism over the
coefficient field precisely if it respects equality of coordinates.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d} {k : Subfield ℂ} {i j : Fin d}

open Parameters Descent Polynomial
variable {L : Subfield ℂ} {σ : ℂ ≃+* ℂ}

theorem IndependentSupport.lift (hu : IndependentSupport k u) (π : Equiv.Perm (Fin d))
    (hb : SameBlocks u (u ∘ π)) :
    ∃ σ, Fixes (coefficientField k u) ∅ σ ∧ σ ∘ u = u ∘ π := by
  letI : Fintype (Set.range u) := (Set.finite_range u).fintype
  let e := (Fintype.equivFin (Set.range u)).symm
  let pick : Set.range u → Fin d := fun z ↦ z.property.choose
  have he (z : Set.range u) : u (pick z) = z.val := z.property.choose_spec
  let f : Set.range u → Set.range u := fun z ↦ ⟨u (π (pick z)),Set.mem_range_self _⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    rw [← he a,← he b]
    exact (hb _ _).mpr (congrArg Subtype.val hab)
  unfold IndependentSupport at hu
  obtain ⟨σ,hσ,hx⟩ := conjugate_independent (hu.comp e e.injective)
    (hu.comp (f ∘ e) (hf.comp e.injective))
  have hs : σ ∘ u = u ∘ π := by
    funext i
    let a : Set.range u := ⟨u i,i,rfl⟩
    obtain ⟨l,hl⟩ := e.surjective a
    have hz : σ (e l).val = u (π (pick (e l))) := congrFun hx l
    rw [hl] at hz
    exact hz.trans ((hb (pick a) i).mp (he a))
  exact ⟨σ,fixes_coefficientField.mpr ⟨hσ,π,hs⟩,hs⟩

theorem IndependentSupport.permutation (hu : IndependentSupport k u)
    (π : Equiv.Perm (Fin d)) :
    (∃ σ, Fixes (coefficientField k u) ∅ σ ∧ σ ∘ u = u ∘ π) ↔ SameBlocks u (u ∘ π) := by
  refine ⟨?_,hu.lift π⟩
  rintro ⟨σ,_,he⟩
  rw [← he]
  exact fun i j ↦ σ.injective.eq_iff.symm


theorem vector_of_coefficients (h : Fixes (coefficientField k u) ∅ σ)
    (he : σ (u i) = u j) : σ ∘ Marked.vector u i = Marked.vector u j := by
  obtain ⟨_,π,hπ⟩ := fixes_coefficientField.mp h
  rw [← Marked.vector_map,hπ]
  have hp := Marked.vector_match π (v := u) (images.refl (u ∘ π)) i
  exact hp.trans (Marked.same_point ((congrFun hπ i).symm.trans he))

theorem IndependentSupport.swap (hu : IndependentSupport k u) (hm : mult u i = mult u j) :
    ∃ σ, Fixes (coefficientField k u) ∅ σ ∧ σ ∘ u = Equiv.swap (u i) (u j) ∘ u := by
  let e := Equiv.swap (u i) (u j)
  have hb : bag (e ∘ u) = bag u := by
    rw [bag,← Multiset.map_map]
    exact Marked.swap_bag hm
  obtain ⟨π,hπ⟩ := bag_eq.mp hb
  have he : e ∘ u = u ∘ π := funext hπ
  obtain ⟨σ,hσ,hv⟩ := hu.lift π (by rw [← he]; exact fun _ _ ↦ e.injective.eq_iff.symm)
  exact ⟨σ,hσ,hv.trans he.symm⟩

end FiniteHilbert.BinaryForms
