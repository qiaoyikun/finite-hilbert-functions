import FiniteHilbert.CommonSelection
import FiniteHilbert.WeightMinimum
import FiniteHilbert.MarkedAppend
import FiniteHilbert.IndependentSimple

/-! Fill the unused degree by singleton blocks and add the
required blocks one by one. The partition itself is independent
of the projective positions. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d r s : ℕ} {u v : Vec d} {z : ℂ} {J : Finset ℕ}

def Weights (u : Vec d) (J : Finset ℕ) := ∀ j ∈ J, ∃ i, mult u i = j

theorem realize_weights (hp : ∀ j ∈ J, 0 < j) (h : demand J ≤ d) :
    ∃ u : Vec d, Weights u J ∧ distinct u = capacity d J := by
  induction J using Finset.induction_on generalizing d with
  | empty =>
    let v : Vec d := fun i ↦ (i.val : ℂ)
    have hi : Function.Injective v := fun _ _ he ↦ Fin.ext (Nat.cast_injective (R := ℂ) he)
    exact ⟨v,by simp [Weights],by simp [simple_support hi,capacity,demand]⟩
  | @insert j J hj ih =>
    have hj' := hp j (Finset.mem_insert_self _ _)
    have hw : demand (insert j J) = j + demand J := Finset.sum_insert hj
    rw [hw] at h
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le' (show j ≤ d by omega)
    obtain ⟨v,hv,hs⟩ := ih (fun l hl ↦ hp l (Finset.mem_insert_of_mem hl))
      (show demand J ≤ r by omega)
    obtain ⟨z,hz⟩ := (Set.finite_range v).exists_notMem
    have hne : ∀ i, z ≠ v i := fun i he ↦ hz ⟨i,he.symm⟩
    refine ⟨Marked.attach j v z,?_,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|h'
      · exact ⟨Fin.natAdd r ⟨0,hj'⟩,Marked.mult_right hne _⟩
      obtain ⟨i,hi⟩ := hv l h'
      exact ⟨Fin.castAdd j i,(Marked.mult_left hne i).trans hi⟩
    rw [Marked.distinct_attach hne hj',hs,capacity,capacity,hw,Finset.card_insert_of_notMem hj]
    omega

def Labels (d : ℕ) (J : Finset ℕ) := ∀ j ∈ J, Valid d j

theorem realize (hv : Labels d J) (h : demand J ≤ d) :
    ∃ u : Vec d, J ⊆ sizes u ∧ distinct u = capacity d J := by
  obtain ⟨u,hw,he⟩ := realize_weights (fun j hj ↦ (hv j hj).1) h
  refine ⟨u,fun j hj ↦ (size_iff (hv j hj).2).mpr ?_,he⟩
  obtain ⟨i,hi⟩ := hw j hj
  exact ⟨i,Or.inl hi⟩

theorem Weights.select (hu : Weights u J) : Nonempty (Selection u J) :=
  choose_points id (fun _ ↦ le_rfl) hu

theorem Weights.support_bound (hu : Weights u J) :
    demand J ≤ d ∧ distinct u ≤ capacity d J := hu.select.some.support_le

theorem Weights.same (hu : Weights u J) (hv : Weights v J)
    (he : distinct u = capacity d J) (he' : distinct v = capacity d J) :
    SameProfile u v :=
  ⟨he.trans he'.symm,funext fun m ↦ (hu.select.some.full_weights he m).trans
    (hv.select.some.full_weights he' m).symm⟩

theorem Weights.transport (hu : Weights u J) (hp : SameProfile u v) : Weights v J := by
  intro j hj
  have h := weightCount_pos.mpr (hu j hj)
  rw [hp.2] at h
  exact weightCount_pos.mp h

end FiniteHilbert.BinaryForms.Common
