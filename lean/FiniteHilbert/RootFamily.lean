import FiniteHilbert.RootRepresentatives
import FiniteHilbert.RootMatchTest

/-!
# A moving fourth point with a prescribed block

The parameter may equal 1 or 2. The three fixed points still determine
the projectivity, so we only delete zero.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

variable {k : ℕ}

abbrev Parameter := {z : ℂ // z ≠ 0}

def moving (d k : ℕ) (t : Parameter) : Vec d := fun i ↦
  if i.val < k then 0 else if i.val = k then 1 else if i.val = k+1 then 2 else t.val

theorem moving_size (hk : Valid d k) (t : Parameter) : k ∈ sizes (moving d k t) := by
  apply size_of_initial hk
  intro i
  unfold moving
  split_ifs <;> norm_num [t.property] <;> omega

theorem fixed_three (hk : Valid d k) (hd : 3 ≤ d-k) :
    ∃ i j l, ∀ t : Parameter,
      moving d k t i = 0 ∧ moving d k t j = 1 ∧ moving d k t l = 2 := by
  have hp : 0 < k := hk.1
  exact ⟨⟨0,by omega⟩,⟨k,by omega⟩,⟨k+1,by omega⟩,fun t ↦ by simp [moving,hp]⟩

theorem moving_count (hk : Valid d k) (hd : 3 ≤ d-k) (t : Parameter) :
    3 ≤ distinct (moving d k t) := by
  obtain ⟨i,j,l,h⟩ := fixed_three hk hd
  obtain ⟨hi,hj,hl⟩ := h t
  exact Finset.two_lt_card_iff.mpr
    ⟨0,1,2,mem_support.mpr ⟨i,hi⟩,mem_support.mpr ⟨j,hj⟩,
      mem_support.mpr ⟨l,hl⟩,by norm_num,by norm_num,by norm_num⟩

theorem moving_separates (hk : Valid d k) (hd : 3 ≤ d-k) {s t : Parameter}
    (h : moving d k t ∈ images (moving d k s)) : s = t := by
  obtain ⟨i,j,l,hf⟩ := fixed_three hk hd
  obtain ⟨hi,hj,hl⟩ := hf s
  obtain ⟨hi',hj',hl'⟩ := hf t
  have e := images.fixed h (i := i) (j := j) (k := l)
    (by rw [hi,hj,hl]; norm_num [Triple]) (hi'.trans hi.symm) (hj'.trans hj.symm)
    (hl'.trans hl.symm)
  apply Subtype.ext
  have eq := congrFun e ⟨k+2,by omega⟩
  simpa [moving] using eq

theorem moving_finite (hk : Valid d k) (hd : 3 ≤ d-k) (v : Vec d) :
    {t | ∃ σ : Equiv.Perm (Fin d), v ∘ σ ∈ images (moving d k t)}.Finite := by
  rw [Set.setOf_exists]
  refine Set.finite_iUnion fun σ ↦ Set.Subsingleton.finite ?_
  exact fun _ hs _ ht ↦ moving_separates hk hd (images.trans hs (images.inverse ht))

end FiniteHilbert.BinaryForms
