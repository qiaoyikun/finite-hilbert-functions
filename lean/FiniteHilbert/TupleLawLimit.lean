import FiniteHilbert.QuadraticArcs
import FiniteHilbert.OrderedRoots

/-! Polynomial quadratic products carry multivariate root limits into law closures. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Collision

variable {n d q : ℕ} {A : Vec n → Projection d q} {S : Set (Vec n)}
  {E : Set (Law (d+q))} {w : Vec n}

theorem family_coordinate (hp : ∀ x y i, PolyOn id (fun v ↦ tensor (A v) x y i))
    (j : LawIndex (d+q)) : PolyOn id (fun v ↦ lawCoordinates (law (A v)) j) := by
  obtain ⟨p,hp'⟩ := Quad.law_poly d q j
  have he (i : Quad.Index d q) : PolyOn id (fun v ↦ entries (A v) i) := by
    obtain ⟨i,k⟩ := i
    induction i using Sym2.ind with
    | _ r s =>
      simp only [entries,← mul_basis,← tensor_apply]
      exact hp _ _ _
  exact (PolyOn.eval (y := fun v ↦ entries (A v)) he p).congr
    (fun v ↦ (hp' _).symm)

theorem family_limit (hp : ∀ x y i, PolyOn id (fun v ↦ tensor (A v) x y i))
    (hw : BinaryForms.Limit S w) (hs : ∀ v ∈ S, law (A v) ∈ E) :
    law (A w) ∈ lawClosure E := by
  refine mem_lawClosure.mpr fun p hm ↦ ?_
  obtain ⟨r,hr⟩ := PolyOn.eval (y := fun v ↦ lawCoordinates (law (A v))) (family_coordinate hp) p
  refine (hr w).trans (hw r fun v hv ↦ ?_)
  exact (hr v).symm.trans (mem_equations.mp hm _ (hs v hv))

end FiniteHilbert.Segre.Collision
