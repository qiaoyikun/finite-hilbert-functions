import FiniteHilbert.QuadraticNormalRank
import FiniteHilbert.ClassTopology

/-! Compute the closure of arbitrary families in quadratic coordinates. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

def coordinateLaws (S : Set (Classes [1,n,q])) : Set (Law (n+q)) :=
  {z | ∃ (y : Classes [1,n,q]) (_ : y ∈ S) (P : Projection n q), law P ∈ orbit y ∧ law P = z}

theorem changes_subset {S : Set (Classes [1,n,q])} (hx : x ∈ S) (ha : law A ∈ orbit x) :
    changes A n q ⊆ lawClosure (coordinateLaws S) := by
  rintro _ ⟨f,g,rfl⟩
  have hs := closure_of_curve (S := coordinateLaws S) (pull_curve A f g)
    (((perturb_good f).and (perturb_good g)).mono fun _ ht ↦
      ⟨x,hx,_,lawOrbit_trans ha (pull_invertible A ht.1 ht.2),rfl⟩) 0
  simpa only [perturb,zero_smul,sub_zero] using hs

theorem coordinate_closure (S : Set (Classes [1,n,q])) (ha : law A ∈ orbit x) :
    x ∈ closure S ↔ law A ∈ lawClosure (coordinateLaws S) := by
  let u : LawSpace [1,n,q] := ⟨law A,orbit_subset x ha⟩
  have hu : x = u.classOf := (eq_ofLaw_iff x u.locus).mpr ha
  rw [hu,Moduli.mem_closure]
  change law A ∈ lawClosure (Presentation.laws S) ↔ _
  constructor
  · intro h
    let f : End ℂ (Vec n) := LinearMap.id
    let g : End ℂ (Vec q) := LinearMap.id
    have ht : Set.MapsTo (restrictLaw f g) (Presentation.laws S)
        (lawClosure (coordinateLaws S)) := by
      intro z hz
      obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp hz
      obtain ⟨P,hp⟩ := projection_in_orbit y
      exact changes_subset hy hp (orbit_restriction f g (lawOrbit_trans (lawOrbit_symm hp) he))
    have hm := map_closure _ (restrict_poly f g) ht h
    rw [restrict_eq,show pull A f g = A from pull_id A,mem_lawClosure,equations_closure] at hm
    exact mem_lawClosure.mpr hm
  · apply lawClosure_mono
    rintro _ ⟨y,hy,P,hp,rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨y,hy,hp⟩

end FiniteHilbert.Segre.Kronecker
