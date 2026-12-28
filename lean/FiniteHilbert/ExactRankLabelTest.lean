import FiniteHilbert.ExactRankLists
import FiniteHilbert.JointRankIsomorphism

/-! The exact-rank diagram deletes precisely the scalar label. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n b m r s z a k : ℕ} {P L M : List ℕ} {x y : Classes [1,n,2]}
variable {u v : RegularClasses s}
variable {α : Type} [PartialOrder α] {e : α ≃o RegularClasses s} {t : α}
open scoped Classical
variable {i j : RankLabel α}
variable {d : ℕ} {D : SmallOrder d} {T : Set (Classes [1,n,2])}

omit [PartialOrder α] in
theorem RankLabel.exact_allowed (n b : ℕ) (i : RankLabel α) :
    Allowed (exactPrefix n b) 0 i ↔ i ≠ .scalar := by
  constructor
  · intro h he
    obtain ⟨j,hj,hp⟩ := h he
    simp only [exactPrefix,List.mem_append,List.mem_replicate,List.mem_singleton] at hj
    omega
  exact fun h he ↦ (h he).elim

theorem RankLabel.exact_diagram (e : α ≃o RegularClasses b) (ht : IsTop t)
    (hn : b < n) (hd : b = r+2) (hr : r ≤ 1)
    (l : Fin d → RankLabel α) (ha : ∀ i, l i ≠ .scalar)
    (hl : ∀ a, a ≠ .scalar → ∃ i, l i = a)
    (hle : ∀ i j, D.enum i ≤ D.enum j ↔ Rel t (l i) (l j)) :
    ∃ E : D.Vertex ≃o exactRank n b, ∀ i, Marks (exactPrefix n b) 0 r e (l i)
      (E (D.enum i)).val := by
  obtain ⟨hs,he⟩ := exact_pair_lists hn hd hr
  exact diagram_on e ht hs hd hr he l (fun i ↦ (exact_allowed _ _ _).mpr (ha i))
    (fun a h ↦ hl a ((exact_allowed _ _ _).mp h)) hle

end FiniteHilbert.Segre.Kronecker
