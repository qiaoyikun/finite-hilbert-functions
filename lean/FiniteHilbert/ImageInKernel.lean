import FiniteHilbert.MirrorWeight

/-!
# A centered square-zero matrix only needs its image and the quotient map
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Parameters FiniteHilbert.Coordinates
open FiniteHilbert.Terminal.Flow
namespace FiniteHilbert.Terminal.Quadrics

variable {n : ℕ} {T : Square n} {a : ℂ}

theorem square_zero_record (k : Subfield ℂ) (T : Square n) (t : ℂ)
    (he : shiftRank T t = overlap (letters T - (t/2) • 1)) :
    trSize k (Flow.entries T) ≤ 2*shiftRank T t*mult T t+1 := by
  let A := letters T - (t/2) • 1
  let C := vectorTransport n
  have hr : LinearMap.range A ≤ LinearMap.ker A := by
    have hi : LinearMap.range A ⊓ LinearMap.ker A = LinearMap.range A :=
      Submodule.eq_of_le_of_finrank_le inf_le_left he.le
    exact inf_eq_left.mp hi
  have hz : C.records A ((⊤ : Submodule ℂ (Vec n)).map A) ∅ := by
    rw [Submodule.map_top]
    intro σ hσ _ x hx
    have h₁ := LinearMap.mem_ker.mp (hr hx)
    have h₂ := LinearMap.mem_ker.mp (hr (hσ x hx))
    rw [h₁,h₂]
    simpa using C.sub σ (0 : Vec n) 0
  obtain ⟨Z,hf,hg,hc⟩ := lift_zero C (stable_top A) Set.finite_empty hz
  rw [Set.ncard_empty,zero_add,restricted_nullity,top_inf_eq,Submodule.map_top] at hc
  exact (entries_bound k hf hg).trans (Nat.add_le_add_right hc 1)

end FiniteHilbert.Terminal.Quadrics
