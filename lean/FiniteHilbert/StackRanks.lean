import FiniteHilbert.Ranks
import FiniteHilbert.Layers

/-! A rank calculation shared by F4 and F10. -/

noncomputable section
namespace FiniteHilbert

variable {P Q : Type} [PartialOrder P] [PartialOrder Q] {p : P} {q : Q}

/-- Glue ranks when each joining edge drops by one. -/
def Glue.level (f : Link P Q) (a : P → ℕ) (b : Q → ℕ) : Glue f → ℕ
  | .upper x => a x
  | .lower y => b y

theorem Glue.unit_steps (f : Link P Q) {a : P → ℕ} {b : Q → ℕ}
    (ha : UnitSteps a) (hb : UnitSteps b) (h : ∀ x, b (f.send x)+1 = a x) :
    UnitSteps (Glue.level f a b) := by
  rintro (x | y) (z | w) hc
  · exact ha (Glue.upper_cov.mp hc)
  · exact (Glue.not_back hc.le).elim
  · obtain rfl := Glue.cross_cov.mp hc
    exact h z
  exact hb (Glue.lower_cov.mp hc)

/-- Prescribe the rank on the first layer, taking the bottom to zero. -/
def Stack.Ranked (S : Stack p) (a : P → ℕ) : Prop :=
  ∃ r : S.V → ℕ, UnitSteps r ∧ r S.bot = 0 ∧ ∀ x, r (S.first.send x) = a x

theorem Stack.Ranked.heights {S : Stack p} {a : P → ℕ} {h : ℕ}
    (hr : S.Ranked a) (he : a p = h) : Ranks S.V (· = h) := by
  obtain ⟨r,hs,h0,h1⟩ := hr
  exact Ranks.unique hs S.bottom S.top h0 ((h1 p).trans he)

theorem Stack.Ranked.prepend [Finite P] {S : Stack q} {b : Q → ℕ}
    (hr : S.Ranked b) (f : Link P Q) (hp : IsTop p) (h : f.send p = q)
    {a : P → ℕ} (ha : UnitSteps a) (e : ∀ x, b (f.send x) + 1 = a x) :
    (S.prepend f hp h).Ranked a := by
  obtain ⟨r,hs,h0,h1⟩ := hr
  let g : Link P S.V := ⟨S.first.send ∘ f.send,S.first.strict.comp f.strict⟩
  refine ⟨Glue.level g a r,Glue.unit_steps g ha hs ?_,h0,fun _ ↦ rfl⟩
  intro z
  change r (S.first.send (f.send z))+1 = a z
  rw [h1,e]

theorem Binary.rows_ranked (j m : ℕ) : (rows j m).Ranked (fun i ↦ i.val + 2*m) := by
  induction m generalizing j with
  | zero =>
    rw [rows]
    exact ⟨(Fin.val : Fin (j+1) → ℕ),fun _ _ h ↦ (chain_cov _ _).mp h,rfl,fun _ ↦ rfl⟩
  | succ m ih =>
    rw [rows]
    refine (ih (j+1)).prepend _ _ _ ?_ ?_
    · intro x y h
      dsimp only
      have := (chain_cov _ _).mp h
      omega
    intro x
    change (x.val + 1) + 2*m + 1 = _
    omega

theorem Binary.ladder_ranks (t : ℕ) : Ranks (ladder t).V (· = t+2) :=
  (rows_ranked t 1).heights rfl

theorem Binary.triangle_ranks (t : ℕ) : Ranks (triangle t).V (· = 2*t+1) :=
  (rows_ranked 1 t).heights (Nat.add_comm _ _)

end FiniteHilbert
