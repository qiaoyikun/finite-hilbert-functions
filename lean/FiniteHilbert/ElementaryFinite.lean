import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Finite definable sets lie in an elementary substructure

For a formula with parameters from an elementary substructure, the
substructure contains the entire solution set or infinitely many solutions.
-/
noncomputable section
open FirstOrder FirstOrder.Language
namespace FiniteHilbert.Diagrams

variable {L : Language} {M α : Type*} [L.Structure M] {S : L.Substructure M}

theorem finite_solutions (he : S.IsElementary) (p : L.Formula (α ⊕ Unit))
    (t : α → S) {T : Set M}
    (hp : ∀ x, x ∈ T ↔ p.Realize (Sum.elim (Subtype.val ∘ t) fun _ ↦ x))
    (hf : (T ∩ (S : Set M)).Finite) : T ⊆ S := by
  let A : L.ElementarySubstructure M := ⟨S,he⟩
  let B := ↥(T ∩ (S : Set M))
  haveI : Finite B := hf.to_subtype
  let w : α ⊕ B → A := Sum.elim t (fun b ↦ ⟨b.val,b.property.2⟩)
  let q : L.Formula ((α ⊕ B) ⊕ Unit) := p.relabel (Sum.map Sum.inl id) ⊓
    Formula.iInf (fun b : B ↦ ((Term.var (.inr ())).equal (Term.var (.inl (.inr b)))).not)
  intro x hx
  by_contra hn
  have hq : (q.iExs Unit).Realize (A.subtype ∘ w) := by
    rw [Formula.realize_iExs]
    refine ⟨fun _ ↦ x,?_⟩
    unfold q
    rw [Formula.realize_inf,Formula.realize_relabel,
      Formula.realize_iInf]
    refine ⟨?_,fun b h ↦ hn ((show x = b.val from h).symm ▸ b.property.2)⟩
    convert (hp x).mp hx using 1
    funext i
    cases i <;> rfl
  rw [A.subtype.map_formula,Formula.realize_iExs] at hq
  obtain ⟨u,hu⟩ := hq
  rw [← A.subtype.map_formula] at hu
  simp only [q,Formula.realize_inf,Formula.realize_relabel,Formula.realize_iInf] at hu
  have hy : (u ()).val ∈ T := by
    apply (hp _).mpr
    convert hu.1 using 1
    funext i
    cases i with
    | inl => rfl
    | inr j => cases j; rfl
  exact hu.2 ⟨(u ()).val,hy,(u ()).property⟩ rfl

theorem infinite_elementary (he : S.IsElementary) [Infinite M] : (S : Set M).Infinite := by
  intro hf
  have h := finite_solutions he (α := Empty) ⊤ Empty.elim (T := Set.univ)
    (fun _ ↦ by simp) (by simpa using hf)
  exact Set.infinite_univ (hf.subset h)

end FiniteHilbert.Diagrams
