import FiniteHilbert.WeightedPencil
import FiniteHilbert.CyclicRecord

/-! Choose a convenient weight before compressing an arbitrary cyclic pencil. -/
noncomputable section
open HilbertModality Module LinearMap Filter Polynomial
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Compression

open Collision Deformation
variable {n m r k s : ℕ} {A : Projection n 2} {B : Projection m 2}
  {D : Projection r 2} {L M : Blocks ℂ}
variable {p q a b u v : ℂ[X]}

abbrev poly (L : Blocks ℂ) := rowPoly L (id : ℂ → ℂ)

theorem poly_monic (L : Blocks ℂ) : (poly L).Monic := row_monic _ _

theorem poly_degree (L : Blocks ℂ) : (poly L).natDegree = size L := row_degree _ _

def coordinate (hp : p.Monic) (hd : p.natDegree = n) : Vec n ≃ₗ[ℂ] AdjoinRoot p :=
  letI := hp.finite_adjoinRoot
  LinearEquiv.ofFinrankEq _ _ (by
    rw [show finrank ℂ (AdjoinRoot p) = p.natDegree from (AdjoinRoot.powerBasis' hp).finrank,hd]
    simp [Vec])

theorem packed_display (hl : valid L) (ha : IsUnit (AdjoinRoot.mk (poly L) a))
    (e : Vec n ≃ₗ[ℂ] AdjoinRoot (poly L)) :
    SymSq.Fixed.Has (display (poly_monic L) a e) (pack L) :=
  display_has _ ha e (cyclic_record hl)

theorem cyclic_coordinates (hA : SymSq.Fixed.Has A L) (ht : Thin L)
    (ha : IsUnit (AdjoinRoot.mk (poly L) a)) :
    ∃ e : Vec n ≃ₗ[ℂ] AdjoinRoot (poly L),
      ∀ x y, tensor A x y = productPair (poly_monic L) a (e x) (e y) := by
  let e := coordinate (poly_monic L) ((poly_degree L).trans hA.size_eq)
  obtain ⟨f,hf⟩ := (packed_display hA.valid ha e).orbit (hA.perm (ht.pack_perm hA.valid).symm)
  refine ⟨f.trans e,fun x y ↦ ?_⟩
  have he := congrArg (fun z ↦ compressed n 2 z) hf
  simp only [compressed_law] at he
  rw [← he,tensor_pull,LinearMap.id_apply,display_eq]
  rfl

end FiniteHilbert.Segre.Compression
