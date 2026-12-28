import FiniteHilbert.ClassTopology
import FiniteHilbert.SurjectiveOpen

/-!
# Polynomial lifts of maps on unmarked classes

A chart consists of a principal open in the law locus and a polynomial
rule for a law representing the prescribed output class there. A chart
at one representative gives charts at every point of its orbit.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Moduli

variable {H K : HF} {f : Classes H → Classes K}

structure LawChart (f : Classes H → Classes K) where
  test : LawPoly (radicalDim H)
  lift : Law (radicalDim H) → Law (radicalDim K)
  poly : ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (lift z) i)
  correct : ∀ a, ∀ z ∈ orbit a, eval (lawCoordinates z) test ≠ 0 → lift z ∈ orbit (f a)

def LocallyPolynomial (f : Classes H → Classes K) : Prop :=
  ∀ b : LawSpace H, ∃ C : LawChart f, b ∈ LawSpace.basic C.test

theorem locallyPolynomial_of_representatives
    (h : ∀ a, ∃ C : LawChart f, ∃ b ∈ orbit a, eval (lawCoordinates b) C.test ≠ 0) :
    LocallyPolynomial f := by
  intro x
  obtain ⟨C,b,hb,ht⟩ := h x.classOf
  obtain ⟨g,hg⟩ := lawOrbit_trans (lawOrbit_symm (law_in_orbit x.locus)) hb
  change ∀ u v, g (x.val u v) = b (g u) (g v) at hg
  have he : transport g x.val = b := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    rw [transport_apply,hg,g.apply_symm_apply,g.apply_symm_apply]
  have hp (p : LawPoly (radicalDim H)) :=
    PolyOn.eval (y := fun z ↦ lawCoordinates (transport g z)) (transport_poly g) p
  obtain ⟨p,heval⟩ := hp C.test
  dsimp only at heval
  refine ⟨⟨p,C.lift ∘ transport g,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨u,hu⟩ := C.poly i
    exact (hp u).congr fun z ↦ (hu _).symm
  · intro a z hz hn
    exact C.correct a _ (lawOrbit_trans hz (transport_mem g z)) (by rwa [heval])
  · change eval (lawCoordinates x.val) p ≠ 0
    rwa [← heval,he]

theorem closure_at_orbit {a : Classes H} {z} (hz : z ∈ orbit a)
    (S : Set (Classes H)) : a ∈ closure S ↔ z ∈ lawClosure (Presentation.laws S) := by
  let b : LawSpace H := ⟨z,orbit_subset a hz⟩
  have he : a = b.classOf := (eq_ofLaw_iff a b.locus).mpr hz
  exact (congrArg (· ∈ closure S) he).to_iff.trans (mem_closure S b)

theorem LocallyPolynomial.continuous (h : LocallyPolynomial f) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro S hS
  apply isClosed_of_closure_subset
  intro a ha
  let b : LawSpace H := ⟨(rep a).val,(rep a).property⟩
  have hb : b.val ∈ orbit a := lawOrbit_refl _
  obtain ⟨C,hC⟩ := h b
  have ht : PolyOn lawCoordinates (fun z ↦ eval (lawCoordinates z) C.test) :=
    ⟨C.test,fun _ ↦ rfl⟩
  have hx := closure_nonzero ((closure_at_orbit hb _).mp ha) ht hC
  change f a ∈ S
  rw [← hS.closure_eq,closure_at_orbit (C.correct a _ hb hC)]
  apply map_closure C.lift C.poly _ hx
  rintro z ⟨hz,hu⟩
  obtain ⟨c,hc,ho⟩ := Set.mem_iUnion₂.mp hz
  exact Set.mem_iUnion₂.mpr ⟨f c,hc,C.correct c z ho hu⟩

end FiniteHilbert.Moduli
