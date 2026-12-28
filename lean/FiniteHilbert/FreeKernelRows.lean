import FiniteHilbert.KernelRows

/-! Simultaneous independence of the kernel rows at a collection of slopes. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

variable {n m k r : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
  {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}

def FreeRows (B : Projection n 2) (t : Vec k) : Prop :=
  ∀ x : Fin k → Vec n, (∀ i, member (tensor B) (atSlope (t i)) (x i) = 0) →
    member (tensor B) first (∑ i, x i) = 0 → ∀ i, x i = 0

theorem empty_free (B : Projection n 2) (t : Vec 0) : FreeRows B t :=
  fun _ _ _ i ↦ Fin.elim0 i

theorem FreeRows.independent (h : FreeRows B t)
    (he : ∀ i, member (tensor B) (atSlope (t i)) (ξ i) = 0)
    (hn : ∀ i, ξ i ≠ 0) :
    LinearIndependent ℂ (fun i ↦ member (tensor B) first (ξ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hz := h (fun i ↦ c i • ξ i)
    (fun j ↦ by rw [map_smul,he,smul_zero]) (by simpa only [map_sum,map_smul] using hc) i
  exact (smul_eq_zero.mp hz).resolve_right (hn i)

theorem FreeRows.bound (h : FreeRows B t) (hs : SingularPencil.Singular B) :
    k ≤ finrank ℂ (Dual ℂ (Vec n)) := by
  choose f hf he using fun i ↦ SingularPencil.singular_iff.mp hs (atSlope (t i))
  have hi := h.independent (ξ := f) (fun i ↦ LinearMap.ext (he i)) hf
  simpa using hi.fintype_card_le_finrank

end FiniteHilbert.Segre.Compression
