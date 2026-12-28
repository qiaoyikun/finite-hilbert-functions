import FiniteHilbert.NamedFibres
import FiniteHilbert.RestrictLabels
import FiniteHilbert.GenericTables

/-!
# Closed specializations of every member of a generic fibre

The same order isomorphism preserves the induced order, the ambient
arrows, and both incidence relations with every named closed target.
The rational formulas hold on this same open set.
-/

noncomputable section
open HilbertModality FiniteHilbert.Diagrams FiniteHilbert.Monomial.Enumerate
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

structure Anchored (S T : Set (Classes H)) extends Matches S T where
  closed : ∀ (x : S) (c : Monomial.Closed H),
    (c.val ≤ (iso x).val ↔ c.val ≤ x.val) ∧ (Arrow (iso x).val c.val ↔ Arrow x.val c.val)

def restrict_named {ι J : Type} (q : J → Fin m → ι) {u v : ι → ℂ}
    (e : Labelled ((p.named q).parts u) ((p.named q).parts v)) (j : J) :
    Anchored (p.fibre (u ∘ q j)) (p.fibre (v ∘ q j)) where
  toMatches := e.part (.inl j)
  closed x c := e.target (i := .inl j) x
    (by rw [p.named_closed]; exact Set.mem_singleton _) (p.named_closed q v c)

theorem generic_anchored :
    ∃ (F : Formulas H m) (w : Fin m → ℕ), (∀ i, 0 < w i) ∧
      p.Applies F (fun i ↦ (w i : ℂ)) ∧
      Generically ⊥ (fun v ↦ p.Applies F v ∧
        Nonempty (Anchored (p.fibre (fun i ↦ (w i : ℂ))) (p.fibre v))) := by
  obtain ⟨F,hf⟩ := p.formulas
  obtain ⟨_,_,hd⟩ := p.anchored.generic
  obtain ⟨w,hw,h,⟨e⟩⟩ := (hf.and hd).integral
  refine ⟨F,w,hw,h,hf.and (hd.mono ?_)⟩
  rintro v ⟨f⟩
  exact ⟨p.restrict_named (fun _ : Unit ↦ id) (u := fun i ↦ (w i : ℂ)) (v := v)
    (e.symm.trans f) ()⟩

theorem line_anchored (q : LinearParameters H 1) :
    ∃ (F : Formulas H 1) (w : ℕ) (s : Set ℂ), 0 < w ∧ s.Finite ∧
      (∀ t ∈ s, IsAlgebraic (⊥ : Subfield ℂ) t) ∧
      q.Applies F (fun _ ↦ (w : ℂ)) ∧
      ∀ v : Fin 1 → ℂ, v 0 ∉ s → q.Applies F v ∧
        Nonempty (Anchored (q.fibre (fun _ ↦ (w : ℂ))) (q.fibre v)) := by
  obtain ⟨F,w,hw,ha,h⟩ := q.generic_anchored
  have he : (fun i ↦ (w i : ℂ)) = (fun _ ↦ (w 0 : ℂ)) := by
    funext i
    rw [Fin.eq_zero i]
  rw [he] at ha h
  obtain ⟨s,hs,ht,hg⟩ := h.line
  exact ⟨F,w 0,s,hw 0,hs,ht,ha,hg⟩

end FiniteHilbert.Parameters.LinearParameters
