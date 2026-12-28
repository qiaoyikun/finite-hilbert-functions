import FiniteHilbert.QuadraticClassClosure

/-! Pass through a family of rectangular restrictions in either dimension. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

theorem rectangular_limit {S : Set (Classes [1,n,q])} {T : Set (Classes [1,m,p])}
    (hs : ∀ y ∈ S, ∀ P : Projection n q, law P ∈ orbit y →
      ∃ t ∈ T, ∃ Q : Projection m p, law Q ∈ orbit t ∧ Restricts Q P)
    (hx : x ∈ closure S) (ha : law A ∈ orbit x) (hb : law B ∈ orbit z)
    (h : Restricts A B) : z ∈ closure T := by
  have ht : changes A m p ⊆ lawClosure (coordinateLaws T) := by
    rintro _ ⟨f,g,rfl⟩
    have hm : Set.MapsTo (restrictLaw f g) (coordinateLaws S) (lawClosure (coordinateLaws T)) := by
      rintro _ ⟨y,hy,P,hp,rfl⟩
      obtain ⟨t,ht,Q,hq,hr⟩ := hs y hy P hp
      rw [restrict_eq]
      exact mem_lawClosure.mpr fun u hu ↦ mem_lawClosure.mp (hr.pull_right f g) u
        (subset_lawClosure_iff.mp (changes_subset ht hq) hu)
    have hv := map_closure _ (restrict_poly f g) hm ((coordinate_closure S ha).mp hx)
    rw [restrict_eq,mem_lawClosure,equations_closure] at hv
    exact mem_lawClosure.mpr hv
  exact (coordinate_closure T hb).mpr (mem_lawClosure.mpr fun u hu ↦
    mem_lawClosure.mp h u (subset_lawClosure_iff.mp ht hu))

end FiniteHilbert.Segre.Kronecker
