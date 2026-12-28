import FiniteHilbert.TwistedDecomposition
import FiniteHilbert.FiniteFields

/-! Transfer moduli fields and parameter counts from independent residuals. -/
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

theorem Presents.fixed_iff (h : Presents L H x) (hu : law H ∈ orbit u)
    (σ : ℂ ≃+* ℂ) : twistOrder σ _ x = x ↔ twistOrder σ _ u = u :=
  (h.stabilizer σ).trans (class_iff (twistProjection_mem σ hu) hu).symm

theorem Presents.moduli (h : Presents L H x) (hu : law H ∈ orbit u) :
    moduliField K x = moduliField K u := by
  ext a
  simp only [mem_moduliField,h.fixed_iff hu]

theorem Presents.field (h : Presents L H x) (hu : law H ∈ orbit u) :
    classField K x = classField K u := by
  rw [classField_moduliField,classField_moduliField,h.moduli K hu]

theorem Presents.count_eq (h : Presents L H x) (hu : law H ∈ orbit u) :
    count K x = count K u := count_eq_of_field (h.field K hu)

end FiniteHilbert.Segre.Kronecker
