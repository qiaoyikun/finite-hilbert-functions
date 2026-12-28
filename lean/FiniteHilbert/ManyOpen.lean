import Mathlib.Topology.Closure
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Counting points in intersections of open sets

If a set of points meets all short intersections and no point is
generic, each such intersection already contains as many points as
the chosen bound. The injection allows an ambient universe change.
-/

open Cardinal
namespace FiniteHilbert

theorem many_open {X : Type*} [TopologicalSpace X] {K : Type} [Infinite K] (S : Set X)
    (e : S ↪ K) (proper : ∀ x : X, (closure {x})ᶜ.Nonempty)
    (meet : ∀ {ι : Type}, #ι < #K → ∀ U : ι → Set X, (∀ i, IsOpen (U i)) →
      (∀ i, (U i).Nonempty) → ∃ x ∈ S, ∀ i, x ∈ U i)
    {κ : Type} (hκ : #κ < #K) (U : κ → Set X)
    (ho : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) :
    Nonempty ({x : X // x ∈ S ∧ ∀ i, x ∈ U i} ≃ K) := by
  let T := {x : X // x ∈ S ∧ ∀ i, x ∈ U i}
  let f : T → K := fun x ↦ e ⟨x.val,x.property.1⟩
  have hf : Function.Injective f :=
    fun _ _ he ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) (e.injective he))
  let b := Equiv.ofInjective f hf
  suffices #(Set.range f) = #K from (Cardinal.eq.mp this).map (b.trans ·)
  refine le_antisymm (mk_set_le _) (le_of_not_gt fun h ↦ ?_)
  let V : κ ⊕ Set.range f → Set X :=
    Sum.elim U fun y ↦ (closure {(b.symm y).val})ᶜ
  have hl : #(κ ⊕ Set.range f) < #K := by
    simpa only [mk_sum,lift_id] using add_lt_of_lt (aleph0_le_mk K) hκ h
  obtain ⟨x,hx,hv⟩ := meet hl V (Sum.rec ho fun y ↦ isClosed_closure.isOpen_compl)
    (Sum.rec hn fun _ ↦ proper _)
  let t : T := ⟨x,hx,fun i ↦ hv (.inl i)⟩
  have he : x ∉ closure {(b.symm (b t)).val} := hv (.inr (b t))
  rw [b.symm_apply_apply] at he
  exact he (subset_closure (Set.mem_singleton x))

end FiniteHilbert
