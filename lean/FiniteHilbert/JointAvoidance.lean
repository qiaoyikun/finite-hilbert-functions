import Mathlib.GroupTheory.CosetCover

/-! Simultaneous nonvanishing modulo prescribed subspaces. -/
noncomputable section
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] [Infinite K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {α I : Type*} [Finite α] [Fintype I] [DecidableEq I]

theorem avoid (p : α → Submodule K V) (hp : ∀ a, p a ≠ ⊤) :
    ∃ x, ∀ a, x ∉ p a := by
  by_contra! h
  have hcov : ⋃ a, (p a : Set V) = Set.univ := Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr (h x)
  obtain ⟨a,ha⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcov
  exact hp a ha

def SeparatelyLinearOrConstant (K : Type*) [Field K] [Module K V] [Module K W]
    (A : (I → V) → W) : Prop :=
  ∀ v i, (∃ f : V →ₗ[K] W, ∀ x, f x = A (Function.update v i x)) ∨
    ∀ x, A (Function.update v i x) = A v

theorem joint (A : α → (I → V) → W) (N : α → Submodule K W)
    (lin : ∀ a, SeparatelyLinearOrConstant K (A a))
    (hne : ∀ a, ∃ v, A a v ∉ N a) :
    ∃ v, ∀ a, A a v ∉ N a := by
  classical
  rcases subsingleton_or_nontrivial V with h | h
  · refine ⟨0,fun a ↦ ?_⟩
    obtain ⟨v,hv⟩ := hne a
    rwa [Subsingleton.elim v 0] at hv
  have aux (s : Finset I) : ∃ v : α → I → V, (∀ a, A a (v a) ∉ N a) ∧
      ∀ i ∈ s, ∀ a b, v a i = v b i := by
    induction s using Finset.induction_on with
    | empty =>
      choose v hv using hne
      exact ⟨v,hv,by simp⟩
    | @insert i s his ih =>
      obtain ⟨v,hv,agree⟩ := ih
      have pick (a : α) : ∃ p : Submodule K V, p ≠ ⊤ ∧
          ∀ x, x ∉ p → A a (Function.update (v a) i x) ∉ N a := by
        rcases lin a (v a) i with ⟨f,hf⟩ | hc
        · refine ⟨(N a).comap f,fun he ↦ hv a ?_,fun x hx ↦ ?_⟩
          · have h : f (v a i) ∈ N a := Submodule.mem_comap.mp (by rw [he]; trivial)
            rwa [hf,Function.update_eq_self] at h
          · rw [← hf]
            exact hx
        · exact ⟨⊥,bot_ne_top,fun x _ ↦ by rw [hc]; exact hv a⟩
      choose p hp gp using pick
      obtain ⟨x,hx⟩ := avoid p hp
      refine ⟨fun a ↦ Function.update (v a) i x,fun a ↦ gp a x (hx a),?_⟩
      intro j hj a b
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp
      · simp [show j ≠ i from fun h ↦ his (h ▸ hj),agree j hj a b]
  obtain ⟨v,hv,ha⟩ := aux Finset.univ
  cases isEmpty_or_nonempty α with
  | inl h => exact ⟨0,isEmptyElim⟩
  | inr h =>
    obtain ⟨b⟩ := h
    refine ⟨v b,fun a ↦ ?_⟩
    rw [show v b = v a from funext fun i ↦ ha i (Finset.mem_univ _) b a]
    exact hv a

end FiniteHilbert.PencilIndex
