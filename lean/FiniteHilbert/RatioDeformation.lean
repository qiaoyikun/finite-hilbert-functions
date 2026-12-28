import FiniteHilbert.SumPresentations

/-! Stable specialization of a ratio with a fixed complementary summand. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}
variable {T : End ℂ U} {S : End ℂ V} {R : End ℂ W}

def Deforms (T : End ℂ U) (S : End ℂ V) : Prop :=
  ∃ P : ℂ → Pair V, PolynomialPair P ∧ Function.Injective (P 0).base ∧
    Presents S (P 0).base (P 0).next ∧ ∀ t, t ≠ 0 → Presents T (P t).base (P t).next

theorem constant_pair (hr : Admits R) :
    ∃ Q : Pair W, Function.Injective Q.base ∧ Presents R Q.base Q.next := by
  obtain ⟨B,hi,hs,ht⟩ := hr
  let Q : Pair W := ⟨B,B.comp R,hs,fun x y ↦ (ht x y).trans (hs x (R y))⟩
  exact ⟨Q,hi,B,LinearMap.id,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Deforms.sum (h : Deforms T S) (hr : Admits R) :
    Deforms (T.prodMap R) (S.prodMap R) := by
  obtain ⟨Q,hi,hq⟩ := constant_pair hr
  obtain ⟨P,hp,hj,h0,ht⟩ := h
  exact ⟨_,hp.sum Q,sum_injective hj hi,h0.sum hq,fun t hn ↦ (ht t hn).sum hq⟩

theorem Deforms.le [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    (h : Deforms T S) (hl : Records T L) (hm : Records S M) {x y : Classes [1,n,2]}
    (hx : Represents L x) (hy : Represents M y) : y ≤ x := by
  obtain ⟨P,hp,hi,h0,ht⟩ := h
  apply hp.le (U := U) hi h0 hm hy
  filter_upwards [eventually_cofinite_ne (0 : ℂ)] with t hn
  exact ⟨T,L,ht t hn,hl,hx⟩

end FiniteHilbert.Segre.Deformation
