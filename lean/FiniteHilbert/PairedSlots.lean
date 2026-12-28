import FiniteHilbert.EvenWeights
import FiniteHilbert.Antipodal

/-! A permutation preserving the weights lifts to a permutation
of all occurrences. Use this for the two halves of every pair. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

theorem permutation_of_matching
    (h : ∀ i, ∃ j, v i = u j ∧ mult v i = mult u j) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, v i = u (π i) := by
  apply bag_eq.mp
  apply Multiset.eq_of_le_of_card_le _ (by simp [bag])
  rw [Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ bag v
  · obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j,he,hm⟩ := h i
    rw [Marked.count_at,he,Marked.count_at,hm]
  rw [Multiset.count_eq_zero_of_notMem hx]
  exact Nat.zero_le _

theorem permute_slots {f : Set.range u → Set.range u} (hf : Function.Injective f)
    (hw : ∀ i, weightLabel u (f i) = weightLabel u i) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, f (slot u i) = slot u (π i) := by
  let y (z : Set.range u) := (f z).val
  have hy : Function.Injective y := Subtype.val_injective.comp hf
  have h (i : Fin d) : ∃ j, (y ∘ slot u) i = u j ∧ mult (y ∘ slot u) i = mult u j := by
    obtain ⟨j,hj⟩ := slot_surjective u (f (slot u i))
    refine ⟨j,congrArg Subtype.val hj.symm,?_⟩
    rw [slot_mult hy,← label_slot,← label_slot u j,hj,hw]
  obtain ⟨π,hπ⟩ := permutation_of_matching h
  exact ⟨π,fun i ↦ Subtype.ext (hπ i)⟩

theorem antipodal_slots {e : Pairs u × Bool ≃ Set.range u}
    (he : ∀ p b, weightLabel u (e (p,b)) = p.fst)
    {y : Pairs u × Bool → ℂ} (hy : ∀ p b, y (p,!b) * σ (y (p,b)) = -1) :
    Antipodal σ (y ∘ e.symm ∘ slot u) := by
  let f (x : Set.range u) := e ((e.symm x).1, !(e.symm x).2)
  have hf (x) : f (f x) = x := by simp [f]
  have hw (x) : weightLabel u (f x) = weightLabel u x := by
    obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective x
    simp [f,he]
  obtain ⟨π,hπ⟩ := permute_slots (Function.LeftInverse.injective hf) hw
  refine ⟨π,fun i ↦ ?_⟩
  simp only [Function.comp_apply,← hπ,f,Equiv.symm_apply_apply]
  exact hy _ _

end FiniteHilbert.BinaryForms.Ordered
