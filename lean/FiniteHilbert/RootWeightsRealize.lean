import FiniteHilbert.RootWeightsList
import FiniteHilbert.MarkedAppend

/-!
# Realizing an arbitrary integer partition by a root vector
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Exact
open scoped Classical

variable {d m n : ℕ} {u v : Vec d} {J : Finset ℕ} {l r : List ℕ}

theorem weights_attach {a : ℂ} (ha : ∀ i, a ≠ u i) (hm : 0 < m) :
    weights (Marked.attach m u a) = m ::ₘ weights u := by
  have h0 : (0 : ℂ) ∉ (support u).image (fun x ↦ (a-x)⁻¹) := by
    simp [Finset.mem_image,mem_support]
    exact fun i ↦ sub_ne_zero.mpr (ha i)
  have hi : Set.InjOn (fun x ↦ (a-x)⁻¹) (support u : Set ℂ) :=
    fun _ _ _ _ h ↦ sub_right_injective (inv_injective h)
  have hz : weightAt (Marked.attach m u a) 0 = m := by
    rw [← Marked.attach_right u a (⟨0,hm⟩ : Fin m),weightAt_eq,Marked.mult_right ha]
  rw [weights,Marked.support_attach u a hm,Finset.insert_val_of_notMem h0,
    Multiset.map_cons,hz,Finset.image_val_of_injOn hi,Multiset.map_map,weights]
  congr 1
  refine Multiset.map_congr rfl fun z hz ↦ ?_
  obtain ⟨i,rfl⟩ := mem_support.mp (show z ∈ support u from hz)
  rw [Function.comp_apply,← Marked.attach_left (l := m) u a i,
    weightAt_eq,Marked.mult_left ha,weightAt_eq]

theorem realize (hp : ∀ a ∈ l, 0 < a) (hs : l.sum = d) :
    ∃ u : Vec d, weights u = ↑l := by
  subst d
  induction l with
  | nil =>
    let u : Vec 0 := Fin.elim0
    exact ⟨u,by simp [weights,support]⟩
  | cons a l ih =>
    obtain ⟨u,hu⟩ := ih (fun i hi ↦ hp i (List.mem_cons_of_mem _ hi))
    obtain ⟨z,hz⟩ := (Set.finite_range u).exists_notMem
    have hne : ∀ i, z ≠ u i := fun i he ↦ hz ⟨i,he.symm⟩
    rw [List.sum_cons,add_comm]
    refine ⟨Marked.attach a u z,?_⟩
    rw [weights_attach hne (hp a (by simp)),hu]
    rfl

end FiniteHilbert.BinaryForms.Exact
