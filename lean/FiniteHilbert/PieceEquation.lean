import FiniteHilbert.MarkedAction
import FiniteHilbert.MultiplicityRows

/-!
# The marked equation over any field containing the field of moduli

The product can be restricted to an arbitrary set of multiplicities.
It is defined over the same field even before separation.
-/
noncomputable section
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
open HilbertModality hiding X
namespace FiniteHilbert.Moments
open Parameters Descent
variable {d t m : ℕ} {u : Vec d} {i j : Fin d} {z : ℂ} {k L : Subfield ℂ}

variable {hd : 2 ≤ d} {P : ℕ → Prop}

theorem piece_fixed (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (t : ℕ) (P : ℕ → Prop) (σ : ℂ ≃+* ℂ) (hs : Fixes L ∅ σ) :
    (piece u t P).map σ.toEquiv.toEmbedding = piece u t P := by
  apply Finset.eq_of_subset_of_card_le _ (by simp)
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_piece.mp hy
  obtain ⟨j,hj,he⟩ := Marked.mem_vectors.mp (marked_subset hL i ⟨σ,hs,rfl⟩)
  exact mem_piece.mpr ⟨j,hj.symm ▸ hi,(sample_of_vector t he.symm).symm⟩

theorem piece_over (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (t : ℕ) (P : ℕ → Prop) :
    distinctProduct (piece u t P) ∈ Polynomial.lifts L.subtype := by
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro n
  refine ⟨⟨_,fixed_iff_mem.mp ?_⟩,rfl⟩
  intro σ hs
  have he : (distinctProduct (piece u t P)).map σ.toRingHom = distinctProduct (piece u t P) := by
    rw [distinctProduct,Polynomial.map_prod]
    conv_rhs => arg 1; rw [← piece_fixed hL t P σ hs]
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl (fun x _ ↦ by rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]; rfl)
  exact (coeff_map σ.toRingHom n).symm.trans (congrArg (fun q : ℂ[X] ↦ q.coeff n) he)

def markedOver (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (t : ℕ) (P : ℕ → Prop) :
    Polynomial L :=
  ((mem_lifts _).mp (piece_over hL t P)).choose


variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)

theorem markedOver_map (t : ℕ) (P : ℕ → Prop) :
    (markedOver hL t P).map (algebraMap L ℂ) = distinctProduct (piece u t P) :=
  ((mem_lifts _).mp (piece_over hL t P)).choose_spec

theorem markedOver_full (t : ℕ) :
    (markedOver hL t (fun _ ↦ True)).map (algebraMap L ℂ) = rootsAt u t := by
  rw [markedOver_map]
  simp [piece,rootsAt,BinaryForms.support]

theorem markedOver_level (t m : ℕ) :
    (markedOver hL t (· = m)).map (algebraMap L ℂ) = levelPoly u t m :=
  markedOver_map hL t _

theorem markedOver_monic (t : ℕ) (P : ℕ → Prop) : (markedOver hL t P).Monic := by
  rw [← monic_map_iff (f := algebraMap L ℂ),markedOver_map]
  exact distinctProduct_monic _

theorem markedOver_separable (t : ℕ) (P : ℕ → Prop) : (markedOver hL t P).Separable := by
  rw [← separable_map (algebraMap L ℂ),markedOver_map]
  exact distinctProduct_separable _

theorem markedOver_degree (ht : Separates u t) (P : ℕ → Prop) :
    (markedOver hL t P).natDegree = (Marked.vectors u P).card := by
  rw [← natDegree_map (algebraMap L ℂ),markedOver_map,distinctProduct_degree,piece_card ht]

theorem markedOver_zero :
    aeval z (markedOver hL t P) = 0 ↔ ∃ i, P (mult u i) ∧ sample u t i = z := by
  rw [← eval_map_algebraMap,markedOver_map,distinctProduct_zero,mem_piece]

include hL in
theorem sample_integral (t : ℕ) (i : Fin d) : IsIntegral L (sample u t i) :=
  ⟨_,markedOver_monic hL t (fun _ ↦ True),(markedOver_zero hL).mpr ⟨i,trivial,rfl⟩⟩

end FiniteHilbert.Moments
