import FiniteHilbert.PolynomialResidualRecovery
import FiniteHilbert.RepresentativeDecomposition
import FiniteHilbert.ExtensionLimits
import FiniteHilbert.ClosedQuadraticRanks
import FiniteHilbert.PencilNormalRank

/-! Cancel a common list of singular blocks in closures of arbitrary families. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {u : Classes [1,r,2]}
variable {v : Classes [1,r,2]}
variable {S T : Set (Classes [1,r,2])}

theorem regular_open (r : ℕ) : IsOpen (SingularPencil.locus r)ᶜ := by
  rw [← isClosed_compl_iff,compl_compl]
  cases r with
  | zero =>
    rw [show SingularPencil.locus 0 = ∅ from Set.eq_empty_iff_forall_notMem.mpr
      fun _ h ↦ Nat.not_lt_zero _ (singular_iff_rank.mp h)]
    exact isClosed_empty
  | succ r =>
    convert normal_closed (r+1) 2 r using 1
    exact Set.ext fun x ↦ singular_iff_rank.trans Nat.lt_succ_iff

theorem cancel_extension (h : Extends L u x) (hx : x ∈ closure (extendSet n L S)) :
    u ∈ closure S := by
  obtain ⟨H,hu,A,ha,h⟩ := h
  obtain ⟨f,hf,h0,he⟩ := recover_family h
  have hm : Set.MapsTo f (coordinateLaws (extendSet n L S)) (lawClosure (coordinateLaws S)) := by
    rintro _ ⟨y,⟨v,hv,hy⟩,Z,hz,rfl⟩
    obtain ⟨R,hr,hv'⟩ := hy.realize hz
    obtain ⟨g,hg⟩ := he hr
    exact changes_subset hv hv' ⟨g,LinearMap.id,hg⟩
  have hc := map_closure f hf hm ((coordinate_closure _ ha).mp hx)
  rw [h0,mem_lawClosure,equations_closure] at hc
  exact (coordinate_closure _ hu).mpr (mem_lawClosure.mpr hc)

theorem Extends.closure_iff (h : Extends L u x) :
    x ∈ closure (extendSet n L S) ↔ u ∈ closure S := by
  refine ⟨cancel_extension h,fun hu ↦ ?_⟩
  have he : extendSet n L S = extendSet n L (S ∩ (SingularPencil.locus r)ᶜ) := by
    ext y
    exact ⟨fun ⟨v,hv,hy⟩ ↦ ⟨v,⟨hv,hy.regular⟩,hy⟩,fun ⟨v,hv,hy⟩ ↦ ⟨v,hv.1,hy⟩⟩
  rw [he]
  exact extension_limit h Set.inter_subset_right ((regular_open r).closure_inter ⟨hu,h.regular⟩)

end FiniteHilbert.Segre.Kronecker
