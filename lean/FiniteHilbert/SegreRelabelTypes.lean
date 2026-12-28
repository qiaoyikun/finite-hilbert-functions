import FiniteHilbert.SegreTypeSize

/-! Relabeling and permuting the blocks preserve the entire Segre type. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}
variable {ι : ℂ → Fin n} {f g : ℂ → ℂ}

theorem relabel_comp (L : Blocks ℂ) (f g : ℂ → ℂ) :
    relabel (relabel L f) g = relabel L (g ∘ f) := by
  simp [relabel,Function.comp_def]

theorem type_subset (hf : Set.InjOn f (rootsOf L)) :
    typeSet n (relabel L f) ⊆ typeSet n L := by
  rintro y ⟨g,hg,hy⟩
  rw [relabel_roots,Finset.coe_image] at hg
  exact ⟨g ∘ f,hg.comp hf (Set.mapsTo_image _ _),by rwa [relabel_comp] at hy⟩

theorem reverse_relabel (hf : Set.InjOn f (rootsOf L)) :
    ∃ g : ℂ → ℂ, Set.InjOn g (rootsOf (relabel L f)) ∧ relabel (relabel L f) g = L := by
  refine ⟨Function.invFunOn f (rootsOf L),?_,?_⟩
  · rw [relabel_roots,Finset.coe_image]
    exact Function.invFunOn_injOn_image _ _
  rw [relabel_comp,relabel_congr (f := Function.invFunOn f (rootsOf L) ∘ f) (g := id)
    (fun _ ht ↦ hf.leftInvOn_invFunOn ht)]
  simp [relabel]

theorem type_relabel (hf : Set.InjOn f (rootsOf L)) :
    typeSet n (relabel L f) = typeSet n L := by
  obtain ⟨g,hg,he⟩ := reverse_relabel hf
  exact Set.Subset.antisymm (type_subset hf) (by simpa only [he] using type_subset (n := n) hg)

theorem type_perm (he : L.Perm M) : typeSet n L = typeSet n M := by
  have ht : rootsOf L = rootsOf M := by
    ext t
    simp only [rootsOf,List.mem_toFinset,(he.map Prod.fst).mem_iff]
  ext x
  exact ⟨fun ⟨f,hf,hx⟩ ↦ ⟨f,ht ▸ hf,Deformation.perm_rep hx (he.map _)⟩,
    fun ⟨f,hf,hx⟩ ↦ ⟨f,ht.symm ▸ hf,Deformation.perm_rep hx (he.symm.map _)⟩⟩

end FiniteHilbert.Segre.Determinants
