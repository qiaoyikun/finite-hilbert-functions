import FiniteHilbert.QuaternaryDimensions

/-! Four covers of codimension two, in contrast to the multiplicity-one rule at finite type. -/
noncomputable section
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.OrbitParam
namespace FiniteHilbert.Segre.Four

def largePairs : Fin 4 → Fin 21 × Fin 21 := ![(5,9),(16,18),(17,19),(18,20)]

theorem large_injective : Function.Injective largePairs :=
  fun _ _ ↦ (by decide : ∀ i j, largePairs i = largePairs j → i = j) _ _

theorem large_spec (i : Fin 4) : (largePairs i).2 ∈ coreOrder.children (largePairs i).1 ∧
    fixedDim (largePairs i).1 - fixedDim (largePairs i).2 = 2 := by
  revert i
  decide

theorem fixed_drop (i j : Fin 21) (h : j ∈ coreOrder.children i) :
    fixedDim i - fixedDim j = 1 ∨ ∃ k, largePairs k = (i,j) := by
  revert i j
  decide

def exceptions (k : Fin 4) : Vertex × Vertex :=
  (.core (largePairs k).1,.core (largePairs k).2)

theorem exceptions_injective : Function.Injective exceptions := by
  intro i j h
  apply large_injective
  exact Prod.ext (Vertex.core.inj (congrArg Prod.fst h)) (Vertex.core.inj (congrArg Prod.snd h))

theorem drops (v w : Vertex) (h : Edge v w) :
    dimension v - dimension w = 1 ∨ ∃ k, exceptions k = (v,w) := by
  cases w with
  | moving _ => cases v <;> exact False.elim h
  | core j =>
    cases v with
    | moving t =>
      change j = 1 at h
      subst j
      exact Or.inl (show 15 - fixedDim 1 = 1 by decide)
    | core i =>
      rcases fixed_drop i j h with hd | ⟨k,hk⟩
      · exact Or.inl hd
      exact Or.inr ⟨k,by rw [exceptions,hk]⟩

theorem exception_drop (k : Fin 4) :
    Edge (exceptions k).1 (exceptions k).2 ∧
      dimension (exceptions k).1 - dimension (exceptions k).2 = 2 :=
  large_spec k

variable {H : HF}

def greaterDrops (H : HF) := {p : Classes H × Classes H //
  Arrow p.1 p.2 ∧ 1 < orbitDimension p.1 - orbitDimension p.2}

def exceptionMap (e : Vertex ≃o Classes H)
    (he : ∀ v, Presentation.fiberDimension (e v) = dimension v) (k : Fin 4) : greaterDrops H :=
  ⟨(e (exceptions k).1,e (exceptions k).2),
    (apply_covBy_apply_iff e).mpr ((vertex_covers _ _).mpr (exception_drop k).1),by
      rw [Presentation.drop_eq,he,he,(exception_drop k).2]
      decide⟩

theorem exception_bijective (e : Vertex ≃o Classes H)
    (he : ∀ v, Presentation.fiberDimension (e v) = dimension v) :
    Function.Bijective (exceptionMap e he) := by
  constructor
  · intro i j h
    have hh := congrArg Subtype.val h
    exact exceptions_injective (Prod.ext (e.injective (congrArg Prod.fst hh))
      (e.injective (congrArg Prod.snd hh)))
  rintro ⟨⟨x,y⟩,h,hd⟩
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rcases drops u v ((vertex_covers _ _).mp ((apply_covBy_apply_iff e).mp h)) with h1|⟨k,hk⟩
  · change 1 < orbitDimension (e u) - orbitDimension (e v) at hd
    rw [Presentation.drop_eq,he,he,h1] at hd
    exact (lt_irrefl _ hd).elim
  refine ⟨k,Subtype.ext ?_⟩
  change (e (exceptions k).1,e (exceptions k).2) = (e u,e v)
  rw [hk]

theorem drop_counts : Nat.card (greaterDrops [1,4,2]) = 4 ∧
    Nat.card (greaterDrops [1,4,8]) = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (exception_bijective diagram dimensions)),
    ← Nat.card_congr (Equiv.ofBijective _ (exception_bijective dualDiagram dual_dimensions)),
    Nat.card_fin]
  exact ⟨rfl,rfl⟩

end FiniteHilbert.Segre.Four
