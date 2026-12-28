import FiniteHilbert.PatternPairs
import FiniteHilbert.Neighbours

/-!
# Cardinalities of constructible families of tuples

No field of definition or invariance hypothesis is needed for this
dichotomy. Some coordinate projection of an infinite family is infinite.
-/

noncomputable section
open HilbertModality Cardinal FiniteHilbert.Moduli
namespace FiniteHilbert.Diagrams

variable {H : HF} {n : ℕ} {P : (Fin n → Classes H) → Prop}

theorem tuples_le_complex (H : HF) (n : ℕ) :
    #(Fin n → Classes H) ≤ lift.{1} #ℂ := by
  rw [mk_arrow,lift_uzero,mk_fin,lift_natCast]
  exact (power_le_power_right (classes_le_complex H)).trans
    (power_nat_le (aleph0_le_lift.mpr (aleph0_le_mk ℂ)))

theorem projection_infinite (h : Infinite {x // P x}) :
    ∃ i : Fin n, {a | ∃ x, P x ∧ x i = a}.Infinite := by
  by_contra! he
  let U := fun i : Fin n ↦ {a | ∃ x, P x ∧ x i = a}
  haveI (i : Fin n) : Finite (U i) := (Set.not_infinite.mp (he i)).to_subtype
  let f : {x // P x} → ∀ i, U i := fun x i ↦ ⟨_,x.val,x.property,rfl⟩
  have hf : Function.Injective f := fun _ _ hg ↦ Subtype.ext
    (funext fun i ↦ congrArg Subtype.val (congrFun hg i))
  exact not_finite_iff_infinite.mpr h (Finite.of_injective f hf)

theorem Testable.continuum (h : Testable P) (hi : Infinite {x // P x}) :
    Nonempty ({x // P x} ≃ ℂ) := by
  obtain ⟨i,he⟩ := projection_infinite hi
  obtain ⟨e⟩ := (h.project i).continuum he
  let U := {a | ∃ x, P x ∧ x i = a}
  let f : {x // P x} → U := fun x ↦ ⟨_,x.val,x.property,rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  apply lift_mk_eq'.mp
  rw [lift_uzero]
  refine le_antisymm ((mk_subtype_le _).trans (tuples_le_complex H n)) ?_
  have hg := lift_mk_le_lift_mk_of_injective (Function.injective_surjInv (e.surjective.comp hf))
  rwa [lift_uzero] at hg

theorem Testable.finite_iff_countable (h : Testable P) :
    Finite {x // P x} ↔ Countable {x // P x} := by
  refine ⟨fun _ ↦ inferInstance,fun hc ↦ ?_⟩
  by_contra hinf
  obtain ⟨e⟩ := h.continuum (not_finite_iff_infinite.mp hinf)
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable e.symm.injective.countable

end FiniteHilbert.Diagrams
