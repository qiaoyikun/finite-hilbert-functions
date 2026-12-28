import FiniteHilbert.TransferPaths

/-! A complete factorization of profile comparison into single transfers. -/
noncomputable section
open Module LinearMap
namespace FiniteHilbert.Segre.Deformation

open scoped Classical
variable {K : Type*} {L M : Blocks K} {a t : K} {m p q j : ℕ}

theorem Dominates.path (h : Dominates L M) (hl : valid L) (hm : valid M)
    (hs : size L = size M) : ∃ k, Path L M k := by
  induction hn : blockSquare L using Nat.strong_induction_on generalizing L with
  | h n ih =>
    by_cases he : L.Perm M
    · exact ⟨0,.perm he⟩
    obtain ⟨a,q,p,s⟩ := h.interval hl hm hs he
    obtain ⟨R,hr⟩ := s.extract h
    let N := withPair a (p-1) (q+1) R
    have hv : valid (withPair a p q R) := fun x hx ↦ hl x (hr.mem_iff.mpr hx)
    have hv' : valid N := (pair_valid ..).mpr ((pair_valid ..).mp hv)
    have hg := s.gap
    have hs' : size N = size M := by
      rw [← hs,show size L = size (withPair a p q R) from (hr.map _).sum_eq]
      exact pair_fixed_size (by omega) _ _
    have ht : blockSquare N < n := hn ▸ transfer_lt hg hr
    obtain ⟨k,hk⟩ := ih _ ht (s.advance h hr) hv' hs' rfl
    exact ⟨k+1,.step hg hr hk⟩

theorem path_iff (hl : valid L) (hm : valid M) :
    (∃ k, Path L M k) ↔ size L = size M ∧ Dominates L M := by
  exact ⟨fun ⟨_,h⟩ ↦ ⟨h.size_eq,h.mono⟩,fun ⟨hs,h⟩ ↦ h.path hl hm hs⟩

end FiniteHilbert.Segre.Deformation
