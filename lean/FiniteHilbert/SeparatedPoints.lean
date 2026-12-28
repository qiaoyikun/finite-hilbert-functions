import FiniteHilbert.ConstructibleCompact
import HilbertModality.FiberDimension

/-!
# Finite sets of separated witnesses in an affine fibre

The forbidden relation may be equality of points or isomorphism of
algebra structures. This distinction matters when counting orbits.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Uniform

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}
  {D : Fibers.Relation κ κ}

theorem pull {α : Type} (h : ConstructibleSet (Fibers.graph R))
    (f : (α → ℂ) → ι → ℂ) (g : (α → ℂ) → κ → ℂ)
    (hf : ∀ i, PolyOn id (fun z ↦ f z i)) (hg : ∀ i, PolyOn id (fun z ↦ g z i)) :
    ConstructibleSet {z | g z ∈ R (f z)} :=
  h.preimage (f := fun z ↦ Sum.elim (f z) (g z))
    (by rintro (i|j); exact hf i; exact hg j)

def separated (R : Fibers.Relation ι κ) (D : Fibers.Relation κ κ) (n : ℕ) (x : ι → ℂ) :=
  ∃ v : Fin n × κ → ℂ,
    (∀ i, (fun k ↦ v (i,k)) ∈ R x) ∧
    ∀ i j, i ≠ j → (fun k ↦ v (j,k)) ∉ D (fun k ↦ v (i,k))

theorem separated_def (h : ConstructibleSet (Fibers.graph R))
    (hd : ConstructibleSet (Fibers.graph D)) (n : ℕ) :
    ConstructibleSet {x | separated R D n x} := by
  let A := ι ⊕ Fin n × κ
  let x (z : A → ℂ) := z ∘ Sum.inl
  let v (i : Fin n) (z : A → ℂ) (k : κ) := z (.inr (i,k))
  have hp (i) := pull h x (v i) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)
  have hq (i j : Fin n) : ConstructibleSet {z | i ≠ j → v j z ∉ D (v i z)} := by
    by_cases he : i = j
    · simpa only [he,ne_eq,not_true_eq_false,false_implies,Set.setOf_true] using
        (constructible_univ (ι := A))
    simp only [he,ne_eq,not_false_eq_true,true_implies]
    exact (pull hd (v i) (v j) (fun _ ↦ PolyOn.coord id _) (fun _ ↦ PolyOn.coord id _)).compl
  have hh := ((constructible_iInter hp).inter (constructible_iInter
    (fun i ↦ constructible_iInter (hq i)))).project
  convert hh using 1
  ext u
  simp only [Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,separated]
  rfl

end FiniteHilbert.Uniform
