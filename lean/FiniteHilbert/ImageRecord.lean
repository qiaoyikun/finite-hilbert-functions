import FiniteHilbert.OperatorLift
import FiniteHilbert.RankDrops

/-!
# Matrix parameters on one or two shifted images
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ V] (C : Transport V ι)

theorem lift_zero (h : Stable A U) {Z : Set ℂ} (hf : Z.Finite)
    (hz : C.records A (U.map A) Z) :
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      Y.ncard ≤ Z.ncard + 2 * finrank ℂ (U.map A) * nullity (part h) := by
  obtain ⟨Y,hy,hs,he⟩ := C.extra h.unshifted
  refine ⟨Z ∪ Y,hf.union hy,?_,(Set.ncard_union_le _ _).trans (Nat.add_le_add le_rfl ?_)⟩
  · intro σ hσ hY
    obtain ⟨hr,hu⟩ := he σ hσ (fun z hy ↦ hY z (.inr hy))
    exact hu (hz σ hr (fun z hz ↦ hY z (.inl hz)))
  rwa [Nat.sub_eq_of_eq_add' (restricted_rank h).symm] at hs

theorem lift_two (h : Stable A U) (ha : a ≠ 0) {Z : Set ℂ} (hf : Z.Finite)
    (hz : C.records A ((U.map (factor A a)).map (factor A (-a))) Z) :
    let R := U.map (factor A a)
    let S := R.map (factor A (-a))
    ∃ Y : Set ℂ, Y.Finite ∧ C.records A U Y ∧
      Y.ncard ≤ Z.ncard + 2 * finrank ℂ S * nullity (factor (part h) (-a)) +
        2 * finrank ℂ R * nullity (factor (part h) a) + 1 := by
  let R := U.map (factor A a)
  let S := R.map (factor A (-a))
  obtain ⟨Y,hy,_,hs,he⟩ := Transport.records.lift C ((h.shifted a).shift (-a)) hz hf
  have he' : C.records A R (insert a Y) := by
    intro σ hr hσ
    exact he σ hr (fun z hz ↦ hσ z (Set.mem_insert_of_mem _ hz))
      (by rw [map_neg,hσ a (Set.mem_insert _ _)])
  obtain ⟨X,hx,hm,hc,hg⟩ := Transport.records.lift C (h.shift a) he' (hy.insert a)
  refine ⟨X,hx,fun σ hu hσ ↦ hg σ hu hσ (hσ _ (hm (Set.mem_insert _ _))),?_⟩
  have hi := Set.ncard_insert_le a Y
  change Y.ncard ≤ Z.ncard + 2 * finrank ℂ S * (finrank ℂ R - finrank ℂ S) at hs
  change X.ncard ≤ _ + 2 * finrank ℂ R * (finrank ℂ U - finrank ℂ R) at hc
  rw [Nat.sub_eq_of_eq_add' (paired_rank h ha).symm] at hs
  rw [Nat.sub_eq_of_eq_add' (shifted_rank h a).symm] at hc
  unfold S at hs
  unfold R at hs hc
  omega

end FiniteHilbert.Terminal.Quadrics
