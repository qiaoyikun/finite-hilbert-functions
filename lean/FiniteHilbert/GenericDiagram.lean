import FiniteHilbert.ClosedTargets

/-!
# The generic diagram on a fibre

Every independent fibre has the same induced order and ambient
data as a fibre at a positive integral tuple. On a line this
remains true outside finitely many algebraic values.
-/

noncomputable section
open HilbertModality FiniteHilbert.Diagrams
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

theorem diagram_at_independent {u : Fin m → ℂ}
    (hu : AlgebraicIndependent (⊥ : Subfield ℂ) u) :
    Generically ⊥ (fun v ↦ Nonempty (Matches (p.fibre u) (p.fibre v))) := by
  obtain ⟨_,_,_,_,h⟩ := p.generic_anchored
  obtain ⟨_,⟨e⟩⟩ := h.independent hu
  exact h.mono fun _ ⟨_,⟨f⟩⟩ ↦ ⟨e.toMatches.symm.trans f.toMatches⟩

theorem generic_diagram :
    ∃ w : Fin m → ℕ, (∀ i, 0 < w i) ∧
      Generically ⊥ (fun v ↦ Nonempty (Matches (p.fibre (fun i ↦ (w i : ℂ))) (p.fibre v))) := by
  obtain ⟨_,w,hw,_,h⟩ := p.generic_anchored
  exact ⟨w,hw,h.mono fun _ ⟨_,⟨e⟩⟩ ↦ ⟨e.toMatches⟩⟩

theorem common_open :
    ∃ (F : Formulas H m) (w : Fin m → ℕ), (∀ i, 0 < w i) ∧
      p.Applies F (fun i ↦ (w i : ℂ)) ∧
      Generically ⊥ (fun v ↦ p.Applies F v ∧
        Nonempty (Matches (p.fibre (fun i ↦ (w i : ℂ))) (p.fibre v))) := by
  obtain ⟨F,w,hw,ha,h⟩ := p.generic_anchored
  exact ⟨F,w,hw,ha,h.mono fun _ ⟨hf,⟨e⟩⟩ ↦ ⟨hf,⟨e.toMatches⟩⟩⟩

theorem line_diagram (q : LinearParameters H 1) :
    ∃ (F : Formulas H 1) (w : ℕ) (s : Set ℂ), 0 < w ∧ s.Finite ∧
      (∀ t ∈ s, IsAlgebraic (⊥ : Subfield ℂ) t) ∧
      q.Applies F (fun _ ↦ (w : ℂ)) ∧
      ∀ v : Fin 1 → ℂ, v 0 ∉ s → q.Applies F v ∧
        Nonempty (Matches (q.fibre (fun _ ↦ (w : ℂ))) (q.fibre v)) := by
  obtain ⟨F,w,s,hw,hs,ht,ha,h⟩ := q.line_anchored
  exact ⟨F,w,s,hw,hs,ht,ha,fun v hv ↦ ⟨(h v hv).1,(h v hv).2.map Anchored.toMatches⟩⟩

end FiniteHilbert.Parameters.LinearParameters
