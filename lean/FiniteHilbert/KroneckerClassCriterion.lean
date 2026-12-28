import FiniteHilbert.KroneckerClassification
import FiniteHilbert.KroneckerClassMatch

/-! Identify equality on the algebra quotient, including all singular classes. -/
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

theorem Presents.eq_iff (h : Presents L H x) (g : Presents M R y) :
    x = y ↔ L.Perm M ∧ Equivalent (tensor H) (tensor R) := by
  obtain ⟨A,ha,h⟩ := h
  obtain ⟨Z,hz,g⟩ := g
  exact (class_iff ha hz).trans (equivalent_iff h g)

theorem Presents.perm (h : Presents L H x) (g : Presents M R x) : L.Perm M :=
  ((h.eq_iff g).mp rfl).1

theorem Presents.residual_size (h : Presents L H x) (g : Presents M R x) : r = s := by
  obtain ⟨w,e,_⟩ := ((h.eq_iff g).mp rfl).2
  simpa only [Vec,finrank_pi,Fintype.card_fin] using e.finrank_eq

theorem classification (n : ℕ) :
    (∀ x : Classes [1,n,2], ∃ (L : List ℕ) (r : ℕ) (H : Projection r 2), Presents L H x) ∧
    (∀ (L : List ℕ) (r : ℕ) (H : Projection r 2),
      (∃ x : Classes [1,n,2], Presents L H x) ↔
        n = r + blockSize L ∧ ¬ SingularPencil.Singular H ∧
        ((∃ k ∈ L, 0 < k) ∨ Function.Surjective H)) ∧
    (∀ {x y : Classes [1,n,2]} {L M : List ℕ} {r s : ℕ} {H : Projection r 2}
      {R : Projection s 2}, Presents L H x → Presents M R y →
      (x = y ↔ L.Perm M ∧ Equivalent (tensor H) (tensor R))) :=
  ⟨presentation,fun _ _ _ ↦ presents_iff,fun h g ↦ h.eq_iff g⟩

end FiniteHilbert.Segre.Kronecker
