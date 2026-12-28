import FiniteHilbert.JointRankRealization

/-! Turn the comparison table into a label-preserving order isomorphism. -/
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

theorem RankLabel.diagram_on (e : α ≃o RegularClasses s) (ht : IsTop t)
    (hs : n = s + blockSize (P ++ [k]))
    (hd : s = r+2) (hr : r ≤ 1)
    (he : T = indexSet n (P ++ [k]) s ∪ indexSet n (P ++ [k+1]) r)
    (l : Fin d → RankLabel α) (ha : ∀ i, Allowed P k (l i))
    (hl : ∀ a, Allowed P k a → ∃ i, l i = a)
    (hle : ∀ i j, D.enum i ≤ D.enum j ↔ Rel t (l i) (l j)) :
    ∃ E : D.Vertex ≃o T, ∀ i, Marks P k r e (l i) (E (D.enum i)).val := by
  choose f hf using fun i ↦ realize e hs hd (l i) (ha i)
  let g : D.Vertex → T := fun i ↦ ⟨f i.idx,by rw [he]; exact (hf _).mem⟩
  have ho (i j : D.Vertex) : g i ≤ g j ↔ i ≤ j :=
    ((hf i.idx).le_iff (hf j.idx) ht hd hr).trans (hle i.idx j.idx).symm
  have hi : Function.Injective g := fun i j h ↦
    le_antisymm ((ho i j).mp h.le) ((ho j i).mp h.ge)
  have hu : Function.Surjective g := by
    rintro ⟨x,hx⟩
    rw [he] at hx
    obtain ⟨a,ha⟩ := label e hx
    obtain ⟨i,rfl⟩ := hl a ha.allowed
    exact ⟨D.enum i,Subtype.ext ((hf i).unique ha hr)⟩
  exact ⟨⟨Equiv.ofBijective g ⟨hi,hu⟩,fun {_ _} ↦ ho _ _⟩,hf⟩

theorem RankLabel.diagram (e : α ≃o RegularClasses s) (ht : IsTop t)
    (hs : n = s + blockSize (P ++ [k])) (hk : ∃ j ∈ P ++ [k], 0 < j)
    (hd : s = r+2) (hr : r ≤ 1)
    (he : T = indexSet n (P ++ [k]) s ∪ indexSet n (P ++ [k+1]) r)
    (l : Fin d → RankLabel α) (hl : Function.Surjective l)
    (hle : ∀ i j, D.enum i ≤ D.enum j ↔ Rel t (l i) (l j)) :
    ∃ E : D.Vertex ≃o T, ∀ i, Marks P k r e (l i) (E (D.enum i)).val :=
  diagram_on e ht hs hd hr he l (fun _ _ ↦ hk) (fun a _ ↦ hl a) hle

end FiniteHilbert.Segre.Kronecker
