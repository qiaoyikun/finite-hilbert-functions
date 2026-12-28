import FiniteHilbert.BracketAction
import FiniteHilbert.BinaryCoefficientField
import FiniteHilbert.MarkedDescent

/-! If an odd family of support points carries distinct equivariant labels,
a change of chart gives coefficients over the base. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Brackets
open BinaryForms Parameters Descent
open scoped Classical

variable {ι : Type} [Fintype ι] {d : ℕ} {u : Vec d} {j : ι → Fin d}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}

theorem coefficients_of_permutation {v : Vec d}
    (h : ∀ σ, Fixes L ∅ σ → ∃ π : Equiv.Perm (Fin d), σ ∘ v = v ∘ π) :
    coefficientField L v = L := by
  refine le_antisymm (fun z hz ↦ fixed_iff_mem.mp ?_) (base_le_coefficientField _ _)
  exact fun σ hs ↦ (fixes_coefficientField.mpr ⟨hs,h σ hs⟩).1 z hz

def Equivariant (L : Subfield ℂ) (u : Vec d) (j : ι → Fin d) (l : ι → ℂ) : Prop :=
  ∀ σ, Fixes L ∅ σ → ∃ (π : Equiv.Perm (Fin d)) (e : Equiv.Perm ι),
    Mobius (u ∘ π) (σ ∘ u) ∧ (∀ i, u (π (j i)) = u (j (e i))) ∧
      ∀ i, σ (l i) = l (e i)

theorem odd_coordinates [Nontrivial ι] (ho : Odd (Fintype.card ι))
    (hx : Function.Injective (u ∘ j)) {l : ι → ℂ} (hl : Function.Injective l)
    (hf : Equivariant L u j l) :
    ∃ v, v ∈ images u ∧ coefficientField L v = L := by
  obtain ⟨r,hr⟩ := ho
  let p : Orders r ι := Fintype.equivOfCardEq ((slots_card r).trans hr.symm)
  obtain ⟨n,hn⟩ := has_code r hl
  obtain ⟨a,b,hb⟩ := coordinates hx hn p (u := u) (by
    rintro _ ⟨i,rfl⟩
    exact ⟨j i,rfl⟩)
  refine ⟨_,hb,coefficients_of_permutation ?_⟩
  intro σ hσ
  obtain ⟨π,e,hp,hj,he⟩ := hf σ hσ
  exact ⟨π,ratio_permute hp hj he r n a b⟩

theorem models_of_coordinates (hd : 2 ≤ d) {v : Vec d} (hv : v ∈ images u)
    (hf : coefficientField L v = L) :
    HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u) := by
  have h := coefficientField_forms hd L v
  rw [hf] at h
  rw [((relationDiagram hd).same _ v).mpr ⟨Equiv.refl _,hv⟩,
    ((outputDiagram hd).same _ v).mpr ⟨Equiv.refl _,hv⟩]
  exact h

end FiniteHilbert.Brackets
