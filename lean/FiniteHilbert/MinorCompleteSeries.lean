import FiniteHilbert.RatioRestriction

/-! The minor space is the complete linear system with the given common orders. -/
noncomputable section
open HilbertModality Module Polynomial FiniteHilbert.Operator FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.PencilIndex
namespace FiniteHilbert.SymSq.Minors

variable {n k : ℕ} {A B : Projection n 2} {F G : Forms 2}

theorem system_local (h : Regular (tensor A) first) (k : ℕ) (t : ℂ) (r : ℕ) :
    system A k ≤ localSpace t 0 r ↔
      ∀ (v : Fin k → Vec n) l, (Polynomial.X - C t)^r ∣ operatorMinor (op h) v l := by
  constructor
  · intro hs v l
    let w := h.pairing.symm ∘ l
    have hw : h.pairing ∘ w = l := funext fun i ↦ h.pairing.apply_symm_apply (l i)
    rw [← hw]
    exact (local_line (ratio_line h v w) t r).mp (hs (mem A v w))
  intro hs
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  exact (local_line (ratio_line h v w) t r).mpr (hs v _)

theorem complete_series (h : Regular (tensor A) first) (hk : k ≤ n)
    {q p : ℂ[X]} (hq : Chart k F q) (hp : evalLine p = restrictLine F) :
    F ∈ system A k ↔ p.natDegree ≤ k ∧
      ∀ t r, system A k ≤ localSpace t 0 r → F ∈ localSpace t 0 r := by
  have ha : p ∈ allSpace (op h) k ↔ F ∈ system A k := by
    constructor
    · intro hm
      have hr : restrictLine F ∈ (system A k).map restrictLine := by
        rw [ratio_image h]
        exact ⟨p,hm,hp⟩
      obtain ⟨G,hG,hg⟩ := hr
      obtain ⟨a,hh⟩ := chart hG
      rwa [← hh.eq_of_restrict hq hg]
    intro hm
    have hr : evalLine p ∈ (allSpace (op h) k).map evalLine := by
      rw [← ratio_image h]
      exact ⟨F,hm,hp.symm⟩
    obtain ⟨a,hh,he⟩ := hr
    rwa [← Polynomial.funext (p := a) (q := p) fun z ↦ congrFun he z]
  rw [← ha,full_span _ hk]
  simp only [system_local h,local_line hp]

end FiniteHilbert.SymSq.Minors
