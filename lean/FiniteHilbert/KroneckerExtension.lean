import FiniteHilbert.ResidualAlgebra

/-! Classify all extensions by a prescribed list and transfer their fields. -/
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
variable {v : Classes [1,r,2]}

theorem Extends.size (h : Extends L u x) : n = r + blockSize L := by
  obtain ⟨_,_,h⟩ := h
  exact h.size

theorem Extends.singular (h : Extends L u x) : x ∈ SingularPencil.locus n ↔ L ≠ [] := by
  obtain ⟨_,_,h⟩ := h
  exact h.singular

theorem Extends.eq_iff (h : Extends L u x) (g : Extends M v y) :
    x = y ↔ L.Perm M ∧ u = v := by
  obtain ⟨_,hu,h⟩ := h
  obtain ⟨_,hv,g⟩ := g
  rw [h.eq_iff g,class_iff hu hv]

theorem extends_iff :
    (∃ x : Classes [1,n,2], Extends L u x) ↔
      n = r + blockSize L ∧ u ∉ SingularPencil.locus r := by
  refine ⟨fun ⟨_,h⟩ ↦ ⟨h.size,h.regular⟩,?_⟩
  rintro ⟨hd,h⟩
  obtain ⟨H,hu⟩ := projection_in_orbit u
  obtain ⟨x,hx⟩ := (presents_iff (L := L) (n := n) (H := H)).mpr
    ⟨hd,mt (SingularPencil.in_locus hu).mpr h,.inr (surj_of_orbit hu)⟩
  exact ⟨x,H,hu,hx⟩

theorem extension_unique (hd : n = r + blockSize L) (h : u ∉ SingularPencil.locus r) :
    ∃! x : Classes [1,n,2], Extends L u x := by
  obtain ⟨x,hx⟩ := extends_iff.mpr ⟨hd,h⟩
  exact ⟨x,hx,fun y hy ↦ (hy.eq_iff hx).mpr ⟨.refl _,rfl⟩⟩

theorem Extends.moduli (h : Extends L u x) : moduliField K x = moduliField K u := by
  obtain ⟨_,hu,h⟩ := h
  exact h.moduli K hu

theorem Extends.count_eq (h : Extends L u x) : count K x = count K u := by
  obtain ⟨_,hu,h⟩ := h
  exact h.count_eq K hu

end FiniteHilbert.Segre.Kronecker
