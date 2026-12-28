import FiniteHilbert.RootCounts

/-!
# Multiplicity data are invariant under projective equivalence
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

theorem images.inverse (h : v ∈ images u) : u ∈ images v := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g.symm,fun i ↦ ?_⟩
  let c := g (tip (u i)) 0
  have hc : c ≠ 0 := head_ne (hg i) (change_ne _ _)
  have he : g.symm (tip (v i)) = c⁻¹ • tip (u i) := by
    apply g.injective
    rw [LinearEquiv.apply_symm_apply,g.map_smul]
    exact (by rw [show g (tip (u i)) = c • tip (v i) from line_rep (hg i),inv_smul_smul₀ hc])
  change OnLine (g.symm (tip (v i))) (u i)
  simp [OnLine,he,mul_comm]

theorem images.distinct_le (h : v ∈ images u) : distinct v ≤ distinct u := by
  have hf : Function.FactorsThrough v u := fun _ _ he ↦ images.repeat_eq h he
  let f := Function.extend u v (fun _ ↦ 0)
  have he : support v = (support u).image f := by
    rw [support,support,Finset.image_image]
    exact congrArg (fun a ↦ Finset.univ.image a) (funext fun i ↦ (hf.extend_apply (fun _ ↦ 0) i).symm)
  rw [distinct,he]
  exact Finset.card_image_le

theorem images.distinct_eq (h : v ∈ images u) : distinct v = distinct u :=
  le_antisymm (images.distinct_le h) (images.distinct_le (images.inverse h))

theorem images.mult_eq (h : v ∈ images u) (i) : mult v i = mult u i := by
  have he : block v i = block u i := by
    ext j
    rw [mem_block,mem_block]
    exact ⟨images.repeat_eq (images.inverse h),images.repeat_eq h⟩
  rw [mult,he]
  rfl

theorem images.sizes_eq (h : v ∈ images u) : sizes v = sizes u := by
  ext k
  simp only [mem_sizes,minor,images.mult_eq h]

theorem distinct_perm (u : Vec d) (σ : Equiv.Perm (Fin d)) :
    distinct (u ∘ σ) = distinct u := by
  have he : support (u ∘ σ) = support u := by
    ext x
    rw [mem_support,mem_support]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨σ i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨σ.symm i,by simpa using hi⟩⟩
  rw [distinct,he]
  rfl

theorem mult_perm (u : Vec d) (σ : Equiv.Perm (Fin d)) (i) :
    mult (u ∘ σ) i = mult u (σ i) := by
  refine Finset.card_bij' (fun j _ ↦ σ j) (fun j _ ↦ σ.symm j) ?_ ?_
    (fun _ _ ↦ σ.symm_apply_apply _) (fun _ _ ↦ σ.apply_symm_apply _)
  · intro j hj
    simpa using hj
  intro j hj
  simpa using hj

theorem sizes_perm (u : Vec d) (σ : Equiv.Perm (Fin d)) :
    sizes (u ∘ σ) = sizes u := by
  ext k
  simp only [mem_sizes,minor,mult_perm]
  exact ⟨fun ⟨i,hi⟩ ↦ ⟨σ i,hi⟩,fun ⟨i,hi⟩ ↦ ⟨σ.symm i,by simpa using hi⟩⟩

end FiniteHilbert.BinaryForms
