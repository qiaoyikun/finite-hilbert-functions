import FiniteHilbert.TopologicalCancellation

/-! Identify the specialization order on each extended regular family. -/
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

theorem Extends.singleton (h : Extends L u x) : extendSet n L {u} = {x} := by
  ext y
  constructor
  · rintro ⟨v,hv,hy⟩
    exact (hy.eq_iff h).mpr ⟨.refl _,hv⟩
  rintro rfl
  exact ⟨u,rfl,h⟩

theorem Extends.le_iff (h : Extends L u x) (g : Extends L v y) : y ≤ x ↔ v ≤ u := by
  rw [← Moduli.specializes_iff,← Moduli.specializes_iff,
    specializes_iff_mem_closure,specializes_iff_mem_closure,← h.singleton]
  exact g.closure_iff

theorem extend_orderIso (hd : n = r + blockSize L) (hs : S ⊆ (SingularPencil.locus r)ᶜ) :
    ∃ e : S ≃o extendSet n L S, ∀ u, Extends L u.val (e u).val := by
  obtain ⟨e,he⟩ := extend_equiv hd hs
  exact ⟨⟨e,fun {u v} ↦ (he v).le_iff (he u)⟩,he⟩

end FiniteHilbert.Segre.Kronecker
