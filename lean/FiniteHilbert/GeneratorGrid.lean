import FiniteHilbert.GeneratorDescent
import FiniteHilbert.RadicalCoordinates
import FiniteHilbert.FormToIdeal
import FiniteHilbert.GridAvoidance

/-!
# Simultaneous rational presentations of a single algebra

One law over the field suffices for the whole presentation orbit.
The opens may involve arbitrary complex coefficients.
-/

noncomputable section
open HilbertModality FiniteHilbert.Parameters MvPolynomial Cardinal
namespace FiniteHilbert.Presentation

variable {H : HF} {a : Classes H} {k : Subfield ℂ}

theorem generator_condition (b : Locus H) (hb : ofLaw b = a)
    {U : Set (Space H)} (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    ∃ P : MvPolynomial (GeneratorIndex H) ℂ, (∃ x, eval x P ≠ 0) ∧
      ∀ s : Param H, s.b = b → eval (generatorData s.L) P ≠ 0 →
        ∃ J, Maps s J ∧ J ∈ U := by
  obtain ⟨J,hJ,hU⟩ := hn
  obtain ⟨t,ht,he⟩ := param_of_law ((show classOf J = a from hJ).trans hb.symm)
  obtain ⟨R,hR,h⟩ := open_pullback ho ht hU
  obtain ⟨P,hp⟩ := fix_law b.val R
  have heval (s : Param H) (hs : s.b = b) :
      eval (input s) R = eval (generatorData s.L) P := by
    unfold input
    rw [hs]
    exact hp _
  exact ⟨P,⟨_,(heval t he).symm.trans_ne hR⟩,fun s hs hv ↦ h s ((heval s hs).trans_ne hv)⟩

theorem stable_grid (ha : Descent.HasForm k a) {κ : Type} (hκ : #κ < #k)
    (U : κ → Set (Space H)) (ho : ∀ j, IsOpen (U j))
    (hn : ∀ j, (fiber a ∩ U j).Nonempty) :
    ∃ p ∈ fiber a, StableOver k p ∧ ∀ j, p ∈ U j := by
  rcases isEmpty_or_nonempty κ with he|hh
  · obtain ⟨p,hp,hs⟩ := stable_of_form ha
    exact ⟨p,hp,hs,fun j ↦ isEmptyElim j⟩
  obtain ⟨j⟩ := hh
  obtain ⟨x,hx,hk⟩ := form_iff_radical_table.mp ha
  rw [tablesOf_eq] at hx
  obtain ⟨β,hβ,rfl⟩ := hx
  let b : Locus H := ⟨β,orbit_subset a hβ⟩
  have hb : ofLaw b = a := ((eq_ofLaw_iff _ _).mpr hβ).symm
  choose P hp h using fun i ↦ generator_condition b hb (ho i) (hn i)
  obtain ⟨v,hv⟩ := Coordinates.grid (K := k) ⟨Subtype.val,Subtype.val_injective⟩ P hκ hp
  obtain ⟨s,hs,hg⟩ := vary b (fun i ↦ (v i : ℂ))
  choose q hq hm using fun i ↦ h i s hs (by rw [hg]; exact hv i)
  refine ⟨q j,(hq j).class_eq.trans ((congrArg ofLaw hs).trans hb),?_,?_⟩
  · apply (hq j).stable
    · rw [hs]; exact hk
    rw [hg]
    rintro _ ⟨i,rfl⟩
    exact (v i).property
  intro i
  rw [(hq j).unique (hq i)]
  exact hm i

end FiniteHilbert.Presentation
