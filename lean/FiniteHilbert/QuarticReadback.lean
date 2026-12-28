import FiniteHilbert.QuarticOrder

/-!
# Reading the invariants in an arbitrary generator pair

Two tuples belonging to a common algebra can be compared directly
on the same radical law. No search for an isomorphism is needed.
-/

noncomputable section
namespace FiniteHilbert.TerminalQuartic

variable {X : Classes H} {p q : Q}

theorem change_between (hp : Has X.out.val p) (hq : Has X.out.val q) :
    ∃ a b c d r, q = (p.change a b c d).times r := by
  obtain ⟨u,v,i,l,he⟩ := (read X.out.property hq (rep_models X)).1
  rw [← he]
  exact (read X.out.property hp (rep_models X)).2 u v i l

theorem null_transport (hp : Has X.out.val p) (hq : Has X.out.val q)
    (h : Null p) : Null q := by
  obtain ⟨a,b,c,d,r,rfl⟩ := change_between hp hq
  constructor
  · rw [Q.I_times,Q.I_change,h.1,mul_zero,mul_zero]
  rw [Q.J_times,Q.J_change,h.2,mul_zero,mul_zero]

theorem parameter_eq (hp : Has X.out.val p) (hq : Has X.out.val q)
    (hn : ¬ Null p) : p.parameter = q.parameter := by
  refine Aligned.eq ?_ hn (mt (null_transport hq hp) hn)
  obtain ⟨a,b,c,d,r,rfl⟩ := change_between hp hq
  unfold Aligned
  rw [Q.I_times,Q.I_change,Q.J_times,Q.J_change]
  ring

open Vertex

/-- Off the squares, the two invariants suffice. -/
theorem ordinary_readback (h : Has X.out.val q)
    (hp : X ≠ diagram Vertex.pure) (hd : X ≠ diagram double) :
    (Null q → X = diagram triple) ∧ (¬ Null q → X = diagram (regular q.parameter)) := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  cases v with
  | pure => exact (hp rfl).elim
  | double => exact (hd rfl).elim
  | triple =>
    have h₀ := null_transport (diagram_has triple) h ((null_iff triple).mpr (Or.inr rfl))
    exact ⟨fun _ ↦ rfl,fun hn ↦ (hn h₀).elim⟩
  | regular t =>
    have h₁ := diagram_has (regular t)
    have hn : ¬ Null (regular t).form := by simp [null_iff]
    have he := parameter_eq h₁ h hn
    rw [Vertex.form,parameter_regular] at he
    exact ⟨fun h₀ ↦ (hn (null_transport h h₁ h₀)).elim,
      fun _ ↦ congrArg (fun s ↦ diagram (regular s)) he⟩

end FiniteHilbert.TerminalQuartic
