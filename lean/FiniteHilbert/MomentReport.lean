import FiniteHilbert.MomentSources
import FiniteHilbert.MomentFields
import FiniteHilbert.MomentInspect
import FiniteHilbert.MomentAnswer

/-! All fields in a terminal binary report refer to the same algebra class. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K : Type*} [Field K] [DecidableEq K] {d n k j : ℕ}
variable {φ : K →+* ℂ} {u v : Fin d → ℂ} {S T : System d K}
variable {H : HilbertModality.HF}
open scoped Classical

open HilbertModality Presentation Moduli
open scoped ENat

open Parameters
variable {D : BinaryForms.Diagram H d}

structure Reports (φ : K →+* ℂ) (S : System d K)
    (D : BinaryForms.Diagram H d) (A : Classes H) : Prop where
  roots : ∃ u, Represents φ S u ∧ A = D.map (-u)
  localData : Describes D S.incidence A
  sourceDim : affineDim (code '' {x | Arrow x A}) = S.incidence.sourceDimension.elim ⊥ natDim
  arithmetic : Arithmetic A (send φ S.signature)

theorem Represents.reports {A : Classes H} (h : Represents φ S u)
    (hD : Marked.Equivariant D) (hd : 0 < d) (he : A = D.map (-u))
    (hf : Arithmetic A (send φ S.signature)) : Reports φ S D A := by
  subst A
  exact ⟨⟨u,h,rfl⟩,h.local_data D hd,h.sourceDimension hD hd,hf⟩

theorem form_report (hd : 2 ≤ d) (φ : K →+* ℂ)
    {b : ℕ → K} (hs : prepare d b = some S) :
    ∃ hb : full (suffix d) (φ ∘ b) ≠ 0,
      let A := atForm hd _ hb
      Reports φ S (relationDiagram hd) A ∧ Reports φ S (outputDiagram hd) ((duality hd).dual A) := by
  obtain ⟨hb,u,hu,h₁,h₂⟩ := prepare_correct hd φ hs
  obtain ⟨_,hx,hy⟩ := signature_arithmetic hd φ (b := b)
    (show signature? d b = some S.signature by rw [signature?,hs]; rfl)
  exact ⟨hb,hu.reports (Marked.relation_equivariant hd) (by omega) h₁ hx,
    hu.reports (Marked.output_equivariant hd) (by omega) h₂ hy⟩

theorem monic_report (hd : 2 ≤ d) (φ : K →+* ℂ) (b : ℕ → K) :
    let S := monicSystem d b
    Reports φ S (relationDiagram hd) (atRelation hd (φ ∘ b)) ∧
      Reports φ S (outputDiagram hd) (atOutput hd (φ ∘ b)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := read_monic hd φ b
  obtain ⟨hx,hy⟩ := monic_arithmetic hd φ b
  exact ⟨hu.reports (Marked.relation_equivariant hd) (by omega) h₁ hx,
    hu.reports (Marked.output_equivariant hd) (by omega) h₂ hy⟩

theorem Reports.compare {A B : Classes H} (h : Reports φ S D A) (g : Reports φ T D B)
    (hd : 0 < d) :
    (S.answer T).Correct A B ∧ (S.signature = T.signature ↔ A = B) := by
  obtain ⟨u,hu,rfl⟩ := h.roots
  obtain ⟨v,hv,rfl⟩ := g.roots
  exact ⟨hu.answer hv D hd,hu.equal hv D hd⟩

end FiniteHilbert.Moments
