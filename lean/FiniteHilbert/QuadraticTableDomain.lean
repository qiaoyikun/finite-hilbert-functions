import FiniteHilbert.PairFamilyGraph
import FiniteHilbert.QuadraticLocus

/-! Use all coefficient vectors of the companion quadratic laws as the parameter space. -/
noncomputable section
open HilbertModality Module LinearMap FiniteHilbert.SymSq
namespace FiniteHilbert.Segre.Kronecker

variable {r : ℕ} {S : Set (Classes [1,r,2])}

theorem entries_onto (n q : ℕ) : Function.Surjective (entries (n := n) (q := q)) := by
  intro c
  refine ⟨(SymSq.basis n).constr ℂ (fun i j ↦ c (i,j)),funext fun i ↦ ?_⟩
  rw [SymSq.entries,Basis.constr_basis]

def tableDomain (S : Set (Classes [1,r,2])) : Set (Quad.Index r 2 → ℂ) :=
  {c | ∃ u ∈ S, Quad.law c ∈ orbit u}

theorem table_domain (hs : Moduli.Constructible S) :
    ConstructibleSet (tableDomain S) := by
  have he : tableDomain S =
      (lawCoordinates ∘ Quad.law) ⁻¹' (lawCoordinates '' Presentation.laws S) := by
    ext c
    constructor
    · rintro ⟨u,hu,hc⟩
      exact ⟨_,Moduli.orbit_in_laws hu hc,rfl⟩
    rintro ⟨z,hz,he⟩
    have h : z = Quad.law c := lawCoordinates_injective he
    subst z
    obtain ⟨u,hu,hc⟩ := Set.mem_iUnion₂.mp hz
    exact ⟨u,hu,hc⟩
  rw [he]
  exact ConstructibleSet.preimage hs (Quad.law_poly r 2)

theorem table_poly {d : ℕ} {f : Law (r+2) → Law d}
    (hf : ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i))
    (i : LawIndex d) :
    PolyOn id (fun c : Quad.Index r 2 → ℂ ↦ lawCoordinates (f (Quad.law c)) i) := by
  obtain ⟨p,hp⟩ := hf i
  exact (PolyOn.eval (y := lawCoordinates ∘ Quad.law) (Quad.law_poly r 2) p).congr
    (fun c ↦ (hp _).symm)

end FiniteHilbert.Segre.Kronecker
