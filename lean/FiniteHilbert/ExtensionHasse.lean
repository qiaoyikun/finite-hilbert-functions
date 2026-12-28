import FiniteHilbert.LocallyClosedExtensions

/-! Cancel any fixed multiset of singular blocks in the ambient Hasse relation. -/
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

theorem Extends.arrow_iff (h : Extends L u x) (g : Extends L v y) :
    Arrow x y ↔ Arrow u v := by
  let U : ↥((SingularPencil.locus r)ᶜ) := ⟨u,h.regular⟩
  let V : ↥((SingularPencil.locus r)ᶜ) := ⟨v,g.regular⟩
  obtain ⟨e,he⟩ := extend_orderIso h.size (Set.Subset.refl (SingularPencil.locus r)ᶜ)
  rw [(h.eq_iff (he U)).mpr ⟨.refl _,rfl⟩,(g.eq_iff (he V)).mpr ⟨.refl _,rfl⟩,
    Moduli.locallyClosed_arrow (extend_locallyClosed n L r) (e U) (e V),Arrow,
    apply_covBy_apply_iff]
  exact (Moduli.locallyClosed_arrow (regular_open r).isLocallyClosed U V).symm

end FiniteHilbert.Segre.Kronecker
