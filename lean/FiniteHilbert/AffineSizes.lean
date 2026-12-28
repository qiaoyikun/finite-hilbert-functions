import FiniteHilbert.SeparatedPoints

/-!
# A uniform cardinal bound for finite fibres of an affine relation
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Uniform

variable {ι κ : Type} [Fintype ι] [Fintype κ] {R : Fibers.Relation ι κ}

theorem diagonal (κ : Type) [Fintype κ] :
    ConstructibleSet (Fibers.graph (ι := κ) (κ := κ) (fun x ↦ {x})) := by
  convert constructible_iInter (fun i : κ ↦ constructible_eq
      (PolyOn.coord (id : (κ ⊕ κ → ℂ) → _) (.inr i)) (PolyOn.coord id (.inl i))) using 1
  ext z
  rw [Set.mem_iInter]
  exact funext_iff

theorem at_least (h : ConstructibleSet (Fibers.graph R)) (n : ℕ) :
    ConstructibleSet {x | Nonempty (Fin n ↪ R x)} := by
  convert separated_def h (diagonal κ) n using 1
  ext x
  constructor
  · rintro ⟨f⟩
    exact ⟨fun p ↦ (f p.1).val p.2,fun i ↦ (f i).property,
      fun i j hij he ↦ hij (f.injective (Subtype.ext (Eq.symm he)))⟩
  rintro ⟨v,hv,he⟩
  let f : Fin n → R x := fun i ↦ ⟨_,hv i⟩
  refine ⟨f,?_⟩
  intro i j hij
  by_contra h
  exact he i j h (congrArg (fun y : R x ↦ y.val) hij.symm)

theorem embedding_iff {A : Type*} {S : Set A} (hs : S.Finite) (n : ℕ) :
    Nonempty (Fin n ↪ S) ↔ n ≤ S.ncard := by
  letI := hs.fintype
  change _ ↔ n ≤ Nat.card S
  rw [Nat.card_eq_fintype_card]
  exact ⟨fun ⟨e⟩ ↦ by simpa using Fintype.card_le_of_embedding e,fun h ↦
    Function.Embedding.nonempty_of_card_le (by simpa using h)⟩

theorem at_most (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite) (n : ℕ) :
    ConstructibleSet {x | (R x).ncard ≤ n} := by
  convert (at_least h (n+1)).compl using 1
  ext x
  rw [Set.mem_compl_iff,Set.mem_setOf_eq,Set.mem_setOf_eq,embedding_iff (hf x)]
  omega

theorem finite_bound (h : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite) :
    ∃ N : ℕ, ∀ x, (R x).ncard ≤ N := by
  obtain ⟨s,hs⟩ := finite_cover (at_most h hf) (fun x ↦ ⟨(R x).ncard,Nat.le_refl _⟩)
  obtain ⟨N,hN⟩ := s.finite_toSet.bddAbove
  refine ⟨N,fun x ↦ ?_⟩
  obtain ⟨n,hn,hx⟩ := hs x
  exact le_trans hx (hN hn)

end FiniteHilbert.Uniform
