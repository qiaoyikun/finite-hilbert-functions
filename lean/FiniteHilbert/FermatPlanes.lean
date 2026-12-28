import FiniteHilbert.FermatTest
import FiniteHilbert.IntermediatePlanes

/-!
# Extending the Fermat relation while preserving all its first-order constraints
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module FiniteHilbert.Presentation
namespace FiniteHilbert.Terminal

variable {H : HF} {r : ℕ}
variable (hd : 2 ≤ lastDegree H)
variable {n : ℕ}

open Submodule

include hd in
theorem probe_nonzero (hn : 0 < embDim H) :
    diagonal H 1 ∉ LinearMap.ker (probes H) := by
  intro hx
  let i : Fin (embDim H) := ⟨0,hn⟩
  have he := congrFun (LinearMap.mem_ker.mp hx) (i,i)
  rw [probes_diag,axis_diagonal hd,Pi.one_apply,Pi.zero_apply] at he
  exact one_ne_zero he

theorem fermat_plane (hn : 0 < embDim H) (h3 : 3 ≤ lastDegree H) (hr : 0 < r)
    (hu : r + embDim H ^ 2 ≤ finrank ℂ (W H) + 1) :
    ∃ S : Submodule ℂ (W H), finrank ℂ S = r ∧ DiagonalTest hd S := by
  have := finiteDimensional_trunc H
  let B := span ℂ {diagonal H 1}
  let K := LinearMap.ker (probes H)
  have hb : diagonal H 1 ∈ B := mem_span_singleton_self _
  have hbk : diagonal H 1 ∉ K := probe_nonzero hd hn
  have hne : diagonal H 1 ≠ 0 := by
    intro h
    exact hbk (h.symm ▸ K.zero_mem)
  have hlo : finrank ℂ B ≤ r := (finrank_span_singleton hne).trans_le hr
  have hk : r-1 ≤ finrank ℂ K := kernel_bound (probes H) (by
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,← sq]
    omega)
  have ht : r ≤ finrank ℂ (B ⊔ K : Submodule ℂ (W H)) := by
    have hs : K < B ⊔ K := lt_of_le_not_ge le_sup_right fun h ↦ hbk (((show B ≤ B ⊔ K from le_sup_left).trans h) hb)
    have := finrank_lt_finrank_of_lt hs
    omega
  obtain ⟨S,h₁,h₂,h₃⟩ := intermediate le_sup_left hlo ht
  exact ⟨S,h₃,fermat_test hd h3 (h₁ hb) h₂⟩

end FiniteHilbert.Terminal
