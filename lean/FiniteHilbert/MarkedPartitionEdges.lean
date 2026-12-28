import FiniteHilbert.TransferPartitionTarget
import FiniteHilbert.TransferByUpperPart
import FiniteHilbert.TwoRootEdgeCount

/-! Index dominance arrows by a partition and the size of its larger moving part. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open Deformation
open scoped Classical PartitionOrder

variable {n m p q r k l : ℕ} {P Q R : Nat.Partition n}

abbrev MarkedPart (n k : ℕ) := {P : Nat.Partition n // ∃ q, Transfer P q (k+1)}

def markedStep (n : ℕ) (e : Σ k : Fin n, MarkedPart n k) : Edges (Nat.Partition n) :=
  let h := e.2.property.choose_spec
  ⟨(e.2.val,h.realize.choose),(transfer_iff _ _).mpr ⟨_,_,h,h.realize.choose_spec⟩⟩

theorem marked_spec (e : Σ k : Fin n, MarkedPart n k) :
    ∃ q, Transfer e.2.val q (e.1.val+1) ∧
      MovesTo e.2.val (markedStep n e).val.2 q (e.1.val+1) :=
  ⟨_,e.2.property.choose_spec,e.2.property.choose_spec.realize.choose_spec⟩

theorem marked_bijective (n : ℕ) : Function.Bijective (markedStep n) := by
  constructor
  · rintro ⟨k,⟨P,hP⟩⟩ ⟨l,⟨R,hR⟩⟩ he
    have h₁ : P = R := congrArg (fun e ↦ e.val.1) he
    subst R
    obtain ⟨q,hq,mq⟩ := marked_spec (n := n) ⟨k,⟨P,hP⟩⟩
    obtain ⟨s,_,ms⟩ := marked_spec (n := n) ⟨l,⟨P,hR⟩⟩
    rw [he] at mq
    have hk : k = l := Fin.ext (Nat.succ.inj (mq.endpoints hq ms).2)
    subst l
    rfl
  rintro ⟨⟨P,Q⟩,he⟩
  obtain ⟨q,p,h,hg⟩ := (transfer_iff P Q).mp he
  have hp := (Multiset.le_sum_of_mem h.upper).trans P.parts_sum.le
  have h₀ := h.gap
  cases p with
  | zero => omega
  | succ p =>
    let e : Σ k : Fin n, MarkedPart n k := ⟨⟨p,hp⟩,P,q,h⟩
    obtain ⟨s,hs,hm⟩ := marked_spec e
    have h' : s = q := hs.unique_lower h
    subst s
    exact ⟨e,Subtype.ext (Prod.ext rfl (hm.unique hg))⟩

theorem partEdges_sum (n : ℕ) : partEdges n = ∑ k ∈ Finset.range n, Nat.card (MarkedPart n k) := by
  rw [partEdges,← Nat.card_congr (Equiv.ofBijective _ (marked_bijective n)),
    Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ Nat.card (MarkedPart n k)) n

end FiniteHilbert.Segre.Collision
