import FiniteHilbert.Realization

/-! For a chain it suffices to check strictness on adjacent pairs. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert

variable {n : ℕ} {H : HF} (r : Fin n → Law (radicalDim H))

theorem chain_down (step : ∀ i j : Fin n, i.val = j.val+1 → Degenerates (r i) (r j))
    (i j : Fin n) (h : j ≤ i) : Degenerates (r i) (r j) := by
  obtain ⟨i,hi⟩ := i
  change j.val ≤ i at h
  induction i,h using Nat.le_induction with
  | base => exact .refl _
  | succ k _ ih =>
    exact (step _ ⟨k,by omega⟩ rfl).trans (ih (by omega))

def chainIso (mem : ∀ i, r i ∈ X H)
    (full : ∀ β ∈ X H, ∃ i, β ∈ lawOrbit (r i))
    (step : ∀ i j : Fin n, i.val = j.val+1 → Degenerates (r i) (r j))
    (strict : ∀ i j : Fin n, i.val = j.val+1 → r i ∉ lawOrbit (r j)) :
    Fin n ≃o Classes H := by
  apply labelIso (fun i ↦ ⟨r i,mem i⟩)
  · exact fun b ↦ full _ b.property
  intro i j
  refine ⟨fun hd ↦ ?_,chain_down (H := H) r step _ _⟩
  by_contra hn
  let k : Fin n := ⟨i.val+1,by omega⟩
  have he : k.val = i.val+1 := rfl
  have hk := hd.trans (chain_down (H := H) r step j k (by omega))
  exact strict k i he (hk.antisymm (step k i he))

end FiniteHilbert
