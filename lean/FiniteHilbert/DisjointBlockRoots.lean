import FiniteHilbert.TranslateBlockRoots

/-! Avoid the roots already present and take the union under an orthogonal sum. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {l : Dual ℂ (Vec 2)}
variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {F : PairMap U} {G : PairMap V} {S T : Finset ℂ}

theorem fresh_nodes (k : ℕ) (S : Finset ℂ) :
    ∃ c, Disjoint (translatedNodes k c) S ∧ (translatedNodes k c).card = k := by
  let T := (S ×ˢ Finset.univ).image fun p : ℂ × Fin k ↦ p.1 - nodes k p.2
  obtain ⟨c,hc⟩ := T.exists_notMem
  refine ⟨c,Finset.disjoint_left.mpr ?_,?_⟩
  · intro t ht hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact hc (Finset.mem_image.mpr ⟨(_,i),
      Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,add_sub_cancel_left _ _⟩)
  rw [translatedNodes,Finset.card_image_of_injective _ (fun _ _ h ↦
    nodes_injective k (add_right_cancel h)),Finset.card_univ,Fintype.card_fin]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

theorem ShowsRoots.transport (h : ShowsRoots G S) (he : Congruent F G) : ShowsRoots F S := by
  have ht (l) : Regular F l ↔ Regular G l := by
    rw [← nullity_zero,← nullity_zero,he.nullity_eq]
  exact ⟨(ht first).mpr h.1,fun t h' ↦ mt (ht _).mp (h.2 t h')⟩

theorem ShowsRoots.sum (h : ShowsRoots F S) (g : ShowsRoots G T) :
    ShowsRoots (orth F G) (S ∪ T) := by
  have ht (l) : Regular (orth F G) l ↔ Regular F l ∧ Regular G l := by
    rw [← nullity_zero,orth_nullity,Nat.add_eq_zero,nullity_zero,nullity_zero]
  refine ⟨(ht _).mpr ⟨h.1,g.1⟩,fun t ht' hr ↦ ?_⟩
  exact (Finset.mem_union.mp ht').elim (fun a ↦ h.2 t a ((ht _).mp hr).1)
    (fun a ↦ g.2 t a ((ht _).mp hr).2)

end FiniteHilbert.Segre.Kronecker
