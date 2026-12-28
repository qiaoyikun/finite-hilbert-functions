import FiniteHilbert.RaiseDependentResidual
import FiniteHilbert.GreatestRegularSpectrum
import FiniteHilbert.IndexOrderType

/-! Labels for a regular order with a scalar minimum and a second maximal vertex. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {α : Type} [PartialOrder α] {e : α ≃o RegularClasses s} {t : α}

inductive RankLabel (α : Type) where
  | regular (i : α)
  | scalar
  | raised
  deriving DecidableEq

namespace RankLabel

def Rel (t : α) : RankLabel α → RankLabel α → Prop
  | .scalar, _ => True
  | .regular i, .regular j => i ≤ j
  | .regular i, .raised => i ≠ t
  | .raised, .raised => True
  | _, _ => False

instance [DecidableEq α] [DecidableLE α] (t : α) : DecidableRel (Rel t) := by
  intro x y
  cases x <;> cases y <;> unfold Rel <;> infer_instance

def Marks (P : List ℕ) (k r : ℕ) (e : α ≃o RegularClasses s) :
    RankLabel α → Classes [1,n,2] → Prop
  | .regular i, x => Extends (P ++ [k]) (e i).val x
  | .scalar, x => x ∈ dependentSet n (P ++ [k]) s
  | .raised, x => x ∈ indexSet n (P ++ [k+1]) r

theorem Marks.mem {i : RankLabel α} (h : Marks P k r e i x) :
    x ∈ indexSet n (P ++ [k]) s ∪ indexSet n (P ++ [k+1]) r := by
  cases i with
  | regular i => exact .inl (extends_mem h)
  | scalar => exact .inl (by rw [index_union]; exact .inr h)
  | raised => exact .inr h

end RankLabel

end FiniteHilbert.Segre.Kronecker
