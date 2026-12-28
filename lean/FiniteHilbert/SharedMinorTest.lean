import FiniteHilbert.MinorProfile

/-! If two minor lines agree after a change of coordinates, apply a test
to a shared generator. Outside width one the test imposes no condition. -/
noncomputable section
open HilbertModality Module Matrix
namespace FiniteHilbert.SymSq.Minors

variable {n q k : ℕ}

variable {A B : Projection n q} {x y : Classes [1,n,q]}

def Reading (x : Classes [1,n,q]) (k : ℕ) (test : Forms q → ℕ) (r : ℕ) : Prop :=
  ∃ P : Projection n q, law P ∈ orbit x ∧
    (width P k = 1 → ∃ F ∈ system P k, F ≠ 0 ∧ test F = r)

theorem Matches.share (h : Matches A B k) (ha : law A ∈ orbit x) (hb : law B ∈ orbit y)
    (test : Forms q → ℕ) : ∃ r, Reading x k test r ∧ Reading y k test r := by
  by_cases hw : width A k = 1
  · obtain ⟨P,hp,he⟩ := h.align hw ha
    have hw' := h.1.symm.trans hw
    have hn : ∃ F ∈ system B k, F ≠ 0 := by
      by_contra! ht
      have hz : system B k = ⊥ := eq_bot_iff.mpr fun f hf ↦ by simp [ht f hf]
      rw [width,hz,finrank_bot] at hw'
      contradiction
    obtain ⟨F,hf,hnf⟩ := hn
    exact ⟨test F,⟨P,hp,fun _ ↦ ⟨F,he.symm ▸ hf,hnf,rfl⟩⟩,B,hb,fun _ ↦ ⟨F,hf,hnf,rfl⟩⟩
  exact ⟨0,⟨A,ha,fun e ↦ (hw e).elim⟩,B,hb,fun e ↦ (hw (h.1.trans e)).elim⟩

end FiniteHilbert.SymSq.Minors
