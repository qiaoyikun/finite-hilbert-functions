import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

/-!
# Multisets and bijections of indices

A coordinate is repeated exactly as often as the corresponding factor.
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {α : Type*}

def bag (u : Fin d → α) : Multiset α := Finset.univ.val.map u

theorem card_fibre [DecidableEq α] (u : Fin d → α) (x) :
    Fintype.card {i // u i = x} = (bag u).count x := by
  rw [Fintype.card_subtype,bag,Multiset.count_map]
  simp only [Finset.card,Finset.filter_val,eq_comm]

theorem bag_perm (v : Fin d → α) (σ : Equiv.Perm (Fin d)) : bag (v ∘ σ) = bag v := by
  have hm : Finset.univ.val.map σ = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [bag,bag,← Multiset.map_map,hm]

theorem bag_eq {u v : Fin d → α} : bag u = bag v ↔
    ∃ σ : Equiv.Perm (Fin d), ∀ i, u i = v (σ i) := by
  classical
  constructor
  · intro he
    let e := fun x ↦ Fintype.equivOfCardEq
      ((card_fibre u x).trans (by rw [he,← card_fibre v x]))
    exact ⟨Equiv.ofFiberEquiv e,fun i ↦ (Equiv.ofFiberEquiv_map e i).symm⟩
  rintro ⟨σ,h⟩
  rw [show u = v ∘ σ from funext h,bag_perm]

end FiniteHilbert.BinaryForms
