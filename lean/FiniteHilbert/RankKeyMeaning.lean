import FiniteHilbert.NamedRankTable
import FiniteHilbert.JointRankRealization

/-! Interpret a key by the residual class or the specified change of minimal index. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Calculator Compression
variable {n b m k r s d : ℕ} {P : List ℕ} {x : Classes [1,n,2]}
variable {α : Type} [PartialOrder α] {e : α ≃o RegularClasses s} {t : α}
variable {T : Set (Classes [1,n,2])} {g : Table}

def binaryName : Fin 2 → String := !["double","simple"]

def ternaryName (i : regularFive.Vertex) : String :=
  !["O1","O2","O3","O4","O5"] i.idx

namespace RankLabel

def key (name : α → String) : RankLabel α → Key
  | .regular i => (0,.inr (name i))
  | .scalar => (0,.inr "scalar")
  | .raised => (0,.inr "raised")

def meaning (P : List ℕ) (k r : ℕ) (e : α ≃o RegularClasses s)
    (name : α → String) (u : Key) (x : Classes [1,n,2]) : Prop :=
  ∃ i, key name i = u ∧ Marks P k r e i x

theorem Marks.label_eq {i j : RankLabel α} (hi : Marks P k r e i x)
    (hj : Marks P k r e j x) (ht : IsTop t) (hd : s = r+2) (hr : r ≤ 1) : i = j := by
  have hij := (hi.le_iff hj ht hd hr).mp le_rfl
  have hji := (hj.le_iff hi ht hd hr).mp le_rfl
  cases i <;> cases j <;> simp only [Rel] at hij hji <;> first
    | rfl
    | exact False.elim hij
    | exact False.elim hji
    | exact congrArg regular (le_antisymm hij hji)

theorem named {D : SmallOrder d} (hD : ∀ i j, D.name i = D.name j → i = j)
    (hg : (Listing.small D hD).table = g) (name : α → String)
    (l : Fin d → RankLabel α) (hn : ∀ i, key name (l i) = (0,.inr (D.name i)))
    (ht : IsTop t) (hd : s = r+2) (hr : r ≤ 1)
    (h : ∃ E : D.Vertex ≃o T, ∀ i, Marks P k r e (l i) (E (D.enum i)).val) :
    NamedTable T g (meaning P k r e name) := by
  obtain ⟨E,hE⟩ := h
  apply named_by (Listing.small D hD) E hg
  rintro ⟨i⟩ u
  change meaning P k r e name u (E (D.enum i)).val ↔ (0,Sum.inr (D.name i)) = u
  rw [← hn]
  constructor
  · rintro ⟨j,hj,hx⟩
    rwa [(hE i).label_eq hx ht hd hr]
  exact fun hu ↦ ⟨l i,hu,hE i⟩

end RankLabel

def regularMeaning (L : List ℕ) (e : α ≃o RegularClasses s)
    (name : α → String) (u : Key) (x : Classes [1,n,2]) : Prop :=
  ∃ i, (0,Sum.inr (name i)) = u ∧ Extends L (e i).val x

theorem regular_named [Finite α] (D : Listing α) (hg : D.table = g)
    (name : α → String) (hn : ∀ i, D.name i = (0,.inr (name i)))
    (E : RegularClasses s ≃o T) (hE : ∀ i : RegularClasses s, Extends P i.val (E i).val) :
    NamedTable T g (regularMeaning P e name) := by
  apply named_by D (e.trans E) hg
  intro i u
  rw [hn]
  constructor
  · rintro ⟨j,hj,hx⟩
    have h : i = j := e.injective (Subtype.ext (((hE (e i)).eq_iff hx).mp rfl).2)
    rwa [h]
  exact fun hu ↦ ⟨i,hu,hE (e i)⟩

end FiniteHilbert.Segre.Kronecker
