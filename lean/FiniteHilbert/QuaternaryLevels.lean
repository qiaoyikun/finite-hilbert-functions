import FiniteHilbert.QuaternaryPanel
import FiniteHilbert.LevelTests

/-! Eleven levels, and an optimal depth-one test with one representative per level. -/
noncomputable section
open HilbertModality FiniteHilbert.Presentation FiniteHilbert.Terminal FiniteHilbert.Diagrams
namespace FiniteHilbert.Segre.Four

open CofiniteDiagram
open BinaryForms (subdiagram)

def representatives : Fin 11 → Fin 21 := ![0,1,4,7,12,14,15,17,18,19,20]

theorem representative_dim (i : Fin 11) :
    fixedDim (representatives i) = 15 - i.val := by revert i; decide

theorem level_index (v : Vertex) : ∃ i : Fin 11, dimension v = 15 - i.val := by
  cases v with
  | core j =>
    change ∃ i : Fin 11, fixedDim j = 15 - i.val
    revert j
    decide
  | moving t => exact ⟨0,rfl⟩

variable {H : HF} (P : Panel H) {S : Set (Classes H)} {n : ℕ}

def Panel.thin := Set.range (fun i ↦ P.labels (.core (representatives i)))

include P in
theorem Panel.one_iff :
    Tests S 1 ↔ ∀ i : Fin 11, ∃ x ∈ S, orbitDimension x = (15 - i.val) + offset H := by
  rw [tests_one]
  constructor
  · intro h i
    have hi := h (P.labels (.core (representatives i)))
    rw [P.orbit,show dimension (.core (representatives i)) = _ from representative_dim i] at hi
    exact hi
  intro h x
  obtain ⟨v,rfl⟩ := P.labels.surjective x
  obtain ⟨i,hi⟩ := level_index v
  rw [P.orbit,hi]
  exact h i

include P in
theorem Panel.one_bound (hf : S.Finite) (ht : Tests S 1) : 11 ≤ S.ncard := by
  choose f hm hl using P.one_iff.mp ht
  refine count_le ?_ hf hm
  intro i j h
  have he := (hl i).symm.trans ((congrArg orbitDimension h).trans (hl j))
  omega

theorem Panel.thin_optimal :
    P.thin.Finite ∧ Tests P.thin 1 ∧ P.thin.ncard = 11 := by
  have hi : Function.Injective representatives :=
    fun _ _ ↦ (by decide : ∀ i j, representatives i = representatives j → i = j) _ _
  refine ⟨Set.finite_range _,P.one_iff.mpr ?_,?_⟩
  · intro i
    refine ⟨_,⟨i,rfl⟩,?_⟩
    rw [P.orbit]
    exact congrArg (· + offset H) (representative_dim i)
  unfold thin
  rw [← Set.image_univ,Set.ncard_image_of_injective _ (fun _ _ h ↦ hi (Vertex.core.inj
    (P.labels.injective h))),Set.ncard_univ,Nat.card_fin]

end FiniteHilbert.Segre.Four
