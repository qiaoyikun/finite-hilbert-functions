import FiniteHilbert.PointOrbits
import FiniteHilbert.PointSpectrum
import HilbertModality.ExtraOrbit

/-!
# Independent finite tuples over a subfield

Maximal coordinate rank is algebraic independence. Two independent
tuples of the same length are conjugate over the base even if the
remaining transcendence degree is zero.
-/

noncomputable section
open HilbertModality AlgebraicIndependent
namespace FiniteHilbert.Parameters

variable {k : Subfield ℂ} {m : ℕ}

theorem range_card_le (x : Fin m → ℂ) : (Set.range x).ncard ≤ m := by
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans ((Set.ncard_univ _).trans (Nat.card_fin m)).le

theorem tuple_rank_le (k : Subfield ℂ) (x : Fin m → ℂ) : trSize k (Set.range x) ≤ m :=
  (trSize_le k (Set.finite_range x)).trans (range_card_le x)

theorem tuple_rank_iff (k : Subfield ℂ) (x : Fin m → ℂ) :
    trSize k (Set.range x) = m ↔ AlgebraicIndependent k x := by
  have hf := Set.finite_range x
  constructor
  · intro hr
    have hc := le_antisymm (range_card_le x) (hr.symm.le.trans (trSize_le k hf))
    have hi : Set.InjOn x Set.univ :=
      Set.injOn_of_ncard_image_eq (by rw [Set.image_univ,hc,Set.ncard_univ,Nat.card_fin])
    have hm : (matroid k ℂ).Indep (Set.range x) := by
      rw [Matroid.indep_iff_eRk_eq_encard_of_finite hf,← trSize_cast k hf,← hf.cast_ncard_eq,hr,hc]
    have hb : AlgebraicIndependent k ((↑) : Set.range x → ℂ) := matroid_indep_iff.mp hm
    exact hb.comp (fun i ↦ ⟨x i,Set.mem_range_self i⟩)
      (fun _ _ he ↦ hi (Set.mem_univ _) (Set.mem_univ _) (congrArg Subtype.val he))
  intro h
  have hm : (matroid k ℂ).Indep (Set.range x) := matroid_indep_iff.mpr h.coe_range
  have he : trSize k (Set.range x) = (Set.range x).ncard :=
    congrArg ENat.toNat hm.eRk_eq_encard
  rw [he,← Set.image_univ,Set.ncard_image_of_injective _ h.injective,
    Set.ncard_univ,Nat.card_fin]

theorem available_tuple (k : Subfield ℂ) (m : ℕ) :
    Available k m ↔ ∃ x : Fin m → ℂ, AlgebraicIndependent k x := by
  have hs : Stable k ∅ (Set.univ : Set (Fin m → ℂ)) := fun _ _ _ _ ↦ trivial
  simpa only [Extra.univ_dim,Fintype.card_fin,le_refl,true_and,Set.mem_univ,tuple_rank_iff] using
    hs.dimension_iff constructible_univ m

private theorem full_tail {x : Fin (m+1) → ℂ} (h : trSize k (Set.range x) = m+1) :
    trSize k (Set.range (Fin.tail x)) = m ∧ x 0 ∉ fieldOf k (Set.range (Fin.tail x)) := by
  have he : Set.range x = insert (x 0) (Set.range (Fin.tail x)) := by
    rw [← Fin.range_cons,Fin.cons_self_tail]
  rw [he] at h
  have hf := Set.finite_range (Fin.tail x)
  have hl := trSize_insert k hf (x 0)
  have hu := tuple_rank_le k (Fin.tail x)
  exact ⟨by omega,fun hz ↦ by rw [trSize_insert_eq k hf hz] at h; omega⟩


theorem conjugate_independent {x y : Fin m → ℂ}
    (hx : AlgebraicIndependent k x) (hy : AlgebraicIndependent k y) :
    ∃ σ, Fixes k ∅ σ ∧ σ ∘ x = y := by
  rw [← tuple_rank_iff] at hx hy
  induction m with
  | zero => exact ⟨_,Fixes.refl k ∅,funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨σ,hσ,he⟩ := ih (full_tail hx).1 (full_tail hy).1
    have hf : Fin.tail (σ ∘ x) = Fin.tail y := he
    have hn := (full_tail ((hσ.point x).trans hx)).2
    rw [hf,Function.comp_apply] at hn
    obtain ⟨τ,hτ,he'⟩ := conjugate_transcendentals hn (full_tail hy).2
    refine ⟨_,hσ.trans (hτ.mono (Set.empty_subset _)),?_⟩
    funext i
    refine Fin.cases he' (fun j ↦ ?_) i
    exact (congrArg τ (congrFun he j)).trans (hτ.2 _ (Set.mem_range_self j))

theorem conjugates_independent {x : Fin m → ℂ} (hx : AlgebraicIndependent k x) :
    conjugates k x = {y | AlgebraicIndependent k y} := by
  ext y
  refine ⟨?_,fun hy ↦ conjugate_independent hx hy⟩
  rintro ⟨σ,hσ,rfl⟩
  exact (tuple_rank_iff _ _).mp ((hσ.point x).trans ((tuple_rank_iff _ _).mpr hx))

end FiniteHilbert.Parameters
