import FiniteHilbert.MinorRatio

/-! The common divisibility of weighted minor spaces measures a kernel exactly. -/
noncomputable section
open HilbertModality Module FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2}

theorem localBound_iff (h : Regular (tensor A) first) (t : ℂ) (j r : ℕ) :
    LocalBound A t j r ↔ r ≤ finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) := by
  rw [← operator_iff]
  constructor
  · intro H k hk v l
    let w := h.pairing.symm ∘ l
    have hw : h.pairing ∘ w = l := funext fun i ↦ h.pairing.apply_symm_apply (l i)
    rw [← hw,← local_iff (ratio_minor h v w t)]
    exact H k hk (mem A v w)
  intro H k hk
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  exact (local_iff (ratio_minor h v w t)).mpr (H k hk v _)

theorem nullity_anti (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hs : ∀ k ≤ n, system A k ≤ system B k) (t : ℂ) (j : ℕ) :
    finrank ℂ (LinearMap.ker (shift (op g) t ^ j)) ≤
      finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) :=
  (localBound_iff h t j _).mp (((localBound_iff g t j _).mpr le_rfl).transfer hs)

end FiniteHilbert.SymSq.Minors
