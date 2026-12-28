import FiniteHilbert.GenericFormula
import FiniteHilbert.PolynomialFibres

/-!
# Constant fibre size on a principal open set over the base
-/

noncomputable section
open HilbertModality FiniteHilbert.Codes
namespace FiniteHilbert.Parameters

variable {ι κ : Type} [Fintype ι] [Fintype κ] {k : Subfield ℂ}
  {R : Fibers.Relation ι κ}

theorem DefinedOver.size_test (h : DefinedOver k (Fibers.graph R))
    (hf : ∀ u, (R u).Finite) (n : ℕ) :
    DefinedOver k {u | (R u).ncard = n} := by
  apply Stable.defined
  · intro σ hσ u hu
    change (R (σ ∘ u)).ncard = n
    rw [Set.ncard_eq_toFinset_card _ (hf _),map_fibre h.stable hf hσ,Finset.card_map,
      ← Set.ncard_eq_toFinset_card _ (hf u)]
    exact hu
  have hm := Uniform.at_most h.constructible hf
  cases n with
  | zero =>
    simpa only [Nat.le_zero] using hm 0
  | succ n =>
    convert (hm (n+1)).diff (hm n) using 1
    ext u
    simp only [Set.mem_setOf_eq,Set.mem_diff]
    omega

theorem DefinedOver.generic_size (h : DefinedOver k (Fibers.graph R))
    (hf : ∀ u, (R u).Finite) :
    ∃ n : ℕ, Generically k (fun u ↦ (R u).ncard = n) := by
  obtain ⟨N,hN⟩ := Uniform.finite_bound h.constructible hf
  obtain ⟨i,hi⟩ := generic_member (fun i : Fin (N+1) ↦ h.size_test hf i.val)
    (fun u ↦ ⟨⟨_,Nat.lt_succ_of_le (hN u)⟩,rfl⟩)
  exact ⟨i.val,hi⟩

theorem DefinedOver.generic_system (h : DefinedOver k (Fibers.graph R))
    (hf : ∀ u, (R u).Finite) :
    ∃ (N n : ℕ) (q : Ratios k ι (DataIndex κ N)), Generically k (fun u ↦
      q.Regular u ∧ Describes (q.value u) (R u) ∧ (R u).ncard = n) := by
  obtain ⟨N,c,hc,hs⟩ := polynomial_fibres h hf
  obtain ⟨q,hq⟩ := hc.generic
  obtain ⟨n,hn⟩ := h.generic_size hf
  exact ⟨N,n,q,(hq.and hn).mono fun u hu ↦ ⟨hu.1.1,hu.1.2.symm ▸ hs u,hu.2⟩⟩

end FiniteHilbert.Parameters
