import FiniteHilbert.RectangularFamilyLimit
import FiniteHilbert.ClosedQuadraticRanks
import FiniteHilbert.AdjoinImage

/-! Adding inactive generators commutes with every closure. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence
namespace FiniteHilbert.Segre.Kronecker

variable {n m q p b : ℕ} {A : Projection n q} {B : Projection m p}
variable {x y : Classes [1,n,q]} {z : Classes [1,m,p]}
open scoped Classical

variable (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m)

theorem adjoin_closure_iff (S : Set (Classes [1,n,q])) (x : Classes [1,n,q]) :
    adjoin hn hq hm x ∈ closure (adjoin hn hq hm '' S) ↔ x ∈ closure S := by
  obtain ⟨P,Q,hp,hq',h⟩ := (adjoin_spec hn hq hm x).1
  constructor
  · intro hx
    refine rectangular_limit ?_ hx hq' hp h.backward
    rintro _ ⟨y,hy,rfl⟩ R hr
    obtain ⟨A,ha⟩ := projection_in_orbit y
    exact ⟨y,hy,A,ha,((adjoin_spec hn hq hm y).1.any ha hr).forward⟩
  intro hx
  refine rectangular_limit ?_ hx hp hq' h.forward
  intro y hy R hr
  obtain ⟨B,hb⟩ := projection_in_orbit (adjoin hn hq hm y)
  exact ⟨_,Set.mem_image_of_mem _ hy,B,hb,((adjoin_spec hn hq hm y).1.any hr hb).backward⟩

theorem adjoin_closure (S : Set (Classes [1,n,q])) :
    closure (adjoin hn hq hm '' S) = adjoin hn hq hm '' closure S := by
  ext z
  constructor
  · intro hz
    have hr : activeDim z ≤ n := closure_minimal
      (show adjoin hn hq hm '' S ⊆ {v | activeDim v ≤ n} from by
        rintro _ ⟨y,hy,rfl⟩
        exact (adjoin_range hn hq hm _).mp (Set.mem_range_self y))
      (active_closed m q n) hz
    obtain ⟨x,rfl⟩ := (adjoin_range hn hq hm z).mpr hr
    exact ⟨x,(adjoin_closure_iff hn hq hm S x).mp hz,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact (adjoin_closure_iff hn hq hm S x).mpr hx

theorem adjoin_embedding : Topology.IsClosedEmbedding (adjoin hn hq hm) := by
  refine .of_continuous_injective_isClosedMap ?_ (adjoin hn hq hm).injective
    (isClosedMap_iff_closure_image.mpr fun S ↦ (adjoin_closure hn hq hm S).le)
  refine continuous_iff_isClosed.mpr fun T ht ↦ isClosed_of_closure_subset ?_
  intro x hx
  exact closure_minimal (Set.image_preimage_subset _ T) ht
    ((adjoin_closure_iff hn hq hm _ x).mpr hx)

end FiniteHilbert.Segre.Kronecker
