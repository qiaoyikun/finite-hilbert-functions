import FiniteHilbert.OrderScores

/-!
# Detecting an automorphism by the images of selected vertices

For each selected point only two images have its score. Once the
images are known, the scores and comparisons to the selected points
distinguish all vertices. The proposed permutations realize every
choice and compose by addition modulo two.
-/

noncomputable section
namespace FiniteHilbert.Symmetry
open SmallOrder

variable {n j : ℕ} (D : SmallOrder n)

/-- A finite certificate, checked directly on the order table. -/
structure Swaps (D : SmallOrder n) (j : ℕ) where
  mark : Fin j → Fin n
  mate : Fin j → Fin n
  diff : ∀ a, mark a ≠ mate a
  options : ∀ a i, score D i = score D (mark a) → i = mark a ∨ i = mate a
  separate : ∀ i k, score D i = score D k →
    (∀ a, Rel D i (mark a) ↔ Rel D k (mark a)) → i = k
  move : Bits j → Fin n → Fin n
  marks : ∀ s a, move s (mark a) = if s a then mate a else mark a
  undo : ∀ s i, move s (move s i) = i
  add : ∀ s t i, move (combine s t) i = move t (move s i)
  order : ∀ s i k, Rel D (move s i) (move s k) ↔ Rel D i k

namespace Swaps
variable {D} (T : Swaps D j)

def act (s : Bits j) : D.Vertex ≃o D.Vertex where
  toFun x := D.enum (T.move s x.idx)
  invFun x := D.enum (T.move s x.idx)
  left_inv x := D.enum.symm.injective (T.undo s x.idx)
  right_inv x := D.enum.symm.injective (T.undo s x.idx)
  map_rel_iff' := T.order s _ _

theorem fixed (e : D.Vertex ≃o D.Vertex)
    (h : ∀ a, perm D e (T.mark a) = T.mark a) (x : D.Vertex) : e x = x := by
  apply D.enum.symm.injective
  refine T.separate _ _ (score_perm e x.idx) ?_
  intro a
  have h' := perm_rel e x.idx (T.mark a)
  rw [h] at h'
  exact h'

def bits (e : D.Vertex ≃o D.Vertex) : Bits j :=
  fun a ↦ decide (perm D e (T.mark a) ≠ T.mark a)

theorem bits_act (s : Bits j) : T.bits (T.act s) = s := by
  funext a
  change decide (T.move s (T.mark a) ≠ T.mark a) = s a
  rw [T.marks]
  cases s a <;> simp [(T.diff a).symm]

theorem act_bits (e : D.Vertex ≃o D.Vertex) : T.act (T.bits e) = e := by
  have hh : ∀ a, T.move (T.bits e) (T.mark a) = perm D e (T.mark a) := by
    intro a
    rw [T.marks,bits]
    rcases T.options _ _ (score_perm e (T.mark a)) with h|h <;> simp [h,(T.diff a).symm]
  let f := T.act (T.bits e)
  have hf : ∀ a, perm D (e.trans f) (T.mark a) = T.mark a := by
    intro a
    change T.move (T.bits e) (perm D e (T.mark a)) = _
    rw [← hh,T.undo]
  apply OrderIso.ext
  funext x
  apply f.injective
  exact (D.enum.symm.injective (T.undo (T.bits e) x.idx)).trans (T.fixed _ hf x).symm

def model : Model D.Vertex j where
  action := ⟨T.act,T.bits,T.bits_act,T.act_bits⟩
  comp s t x := D.enum.symm.injective (T.add s t x.idx)

end Swaps

end FiniteHilbert.Symmetry
