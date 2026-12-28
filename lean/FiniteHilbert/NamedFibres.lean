import FiniteHilbert.DiagramStrata
import FiniteHilbert.RationalClosed
import FiniteHilbert.ClosedEnumeration

/-!
# Several parameter fibres together with every closed class

Use the actual shifted monomial diagrams in the calculator as names.
A coordinate map picks the parameters for each of the indicated
fibres. The same coordinate may occur in more than one fibre.
-/

noncomputable section
open HilbertModality FiniteHilbert.Monomial.Enumerate FiniteHilbert.Projection
  FiniteHilbert.Diagrams
namespace FiniteHilbert.Parameters.LinearParameters

variable {H : HF} {m : ℕ} (p : LinearParameters H m)

variable {ι J : Type} (q : J → Fin m → ι)

abbrev Label (H : HF) (J : Type) := J ⊕ ↥(diagrams H)

def namedParts (z : ι → ℂ) : Label H J → Set (Classes H) :=
  Sum.elim (fun j ↦ p.fibre (z ∘ q j)) (fun D ↦ {(classify H D).val})

def named : Diagrams.Family ⊥ ι (Label H J) H where
  parts := p.namedParts q
  finite z := Sum.rec (fun _ ↦ p.finite _) (fun _ ↦ Set.finite_singleton _)
  defined := by
    rintro (j|D)
    · exact p.fibre_defined.reindex (Sum.map (q j) id)
    simp only [namedParts,Sum.elim_inr,Set.image_singleton]
    exact (closed_label (classify H D)).reindex Sum.inr

theorem named_fibre (z : ι → ℂ) (j : J) :
    (p.named q).parts z (.inl j) = p.fibre (z ∘ q j) := rfl

theorem named_closed (z : ι → ℂ) (a : Monomial.Closed H) :
    (p.named q).parts z (.inr ((classify H).symm a)) = {a.val} := by
  change {(classify H ((classify H).symm a)).val} = {a.val}
  rw [Equiv.apply_symm_apply]

abbrev configuration (J : Type) :=
  p.named (fun (j : J) (t : Fin m) ↦ (j,t))

abbrev anchored := p.named (fun _ : Unit ↦ id)

theorem fixes_closed {u v : ι → ℂ} (e : Labelled ((p.named q).parts u) ((p.named q).parts v))
    (a : Monomial.Closed H) :
    ∃ x : (p.named q).vertices u, x.val = a.val ∧ (e.iso x).val = a.val := by
  have h : a.val ∈ (p.named q).parts u (.inr ((classify H).symm a)) := by
    rw [p.named_closed]
    exact Set.mem_singleton _
  exact ⟨⟨_,Set.mem_iUnion.mpr ⟨_,h⟩⟩,rfl,e.fixed h (p.named_closed q v a) _ rfl⟩

end FiniteHilbert.Parameters.LinearParameters
