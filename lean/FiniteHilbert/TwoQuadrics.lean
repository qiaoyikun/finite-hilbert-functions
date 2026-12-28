import FiniteHilbert.PinnedMatrix

/-!
# Joint parameter bound for two distinct weights on quadrics

The two matrix estimates use one common set of scalar parameters.
Their reflection losses pay for all of those parameters beyond the
two centers, including the corrections at the centers themselves.
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

open scoped Classical

variable {n : ℕ}

theorem distinct_matrix (k : Subfield ℂ) (T : Square n) {t s : ℂ} (h : t ≠ s) :
    trSize k (Flow.entries T) + size (letters T - (t/2) • 1) false +
      size (letters T - (s/2) • 1) false ≤ n^2 + 2 := by
  let S := (finite_weights T).toFinset
  have hs : ∀ x, x ∈ S ↔ 0 < mult T x := fun _ ↦ Set.Finite.mem_toFinset _
  obtain ⟨Z,hz,ht,hu,hp,hb⟩ := loss_record S (mult T) hs h n
    (fun x ↦ by have := mult_rank T x; omega)
  have he : ∀ z, 0 < mult T z → pinned Z z := fun z h ↦ hp z ((hs z).mpr h)
  have := pinned_cost k T S hz ht he
  have := pinned_cost k T S hz hu he
  omega

variable {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
include hd

theorem distinct_cost (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (he : t ≠ s) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      finrank ℂ ((induced h T).eigenspace s) ≤ (embDim H)^2 + 2 := by
  have := distinct_matrix k T he
  have := eigenspace_size hd T t h
  have := eigenspace_size hd T s h
  omega

end FiniteHilbert.Terminal.Quadrics
