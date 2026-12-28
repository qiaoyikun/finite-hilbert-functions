import FiniteHilbert.DependentResidualField

/-! Extract the unique regular algebra class of every independent residual. -/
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
open Parameters
variable {u : Classes [1,r,2]} (K : Subfield ℂ)

def Extends (L : List ℕ) (u : Classes [1,r,2]) (x : Classes [1,n,2]) : Prop :=
  ∃ H : Projection r 2, law H ∈ orbit u ∧ Presents L H x

theorem residual_class :
    (∃ u : Classes [1,r,2], law H ∈ orbit u) ↔ Function.Surjective H := by
  refine ⟨fun ⟨_,h⟩ ↦ surj_of_orbit h,fun h ↦ ?_⟩
  have hr := Nat.zero_lt_of_lt (surjective_iff.mp h first first_ne)
  let X : Locus [1,r,2] := ⟨law H,SymSq.mem hr (by decide) h⟩
  exact ⟨ofLaw X,law_in_orbit X⟩

theorem Presents.independent (h : Presents L H x) (g : Presents M R x) :
    Function.Surjective H ↔ Function.Surjective R := by
  have he := ((h.eq_iff g).mp rfl).2
  exact ⟨he.independent,he.symm.independent⟩

theorem Presents.extends_iff (h : Presents L H x) :
    (∃ u : Classes [1,r,2], Extends L u x) ↔ Function.Surjective H := by
  constructor
  · rintro ⟨u,R,hu,g⟩
    exact (g.independent h).mp (surj_of_orbit hu)
  intro hs
  obtain ⟨u,hu⟩ := residual_class.mpr hs
  exact ⟨u,H,hu,h⟩

theorem Extends.regular (h : Extends L u x) : u ∉ SingularPencil.locus r := by
  obtain ⟨H,hu,h⟩ := h
  exact mt (SingularPencil.in_locus hu).mp h.regular

theorem Extends.unique {v : Classes [1,r,2]} (h : Extends L u x) (g : Extends M v x) :
    L.Perm M ∧ u = v := by
  obtain ⟨_,hu,h⟩ := h
  obtain ⟨_,hv,g⟩ := g
  exact ⟨h.perm g,(class_iff hu hv).mpr ((h.eq_iff g).mp rfl).2⟩

end FiniteHilbert.Segre.Kronecker
