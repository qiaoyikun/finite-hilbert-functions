import FiniteHilbert.RootInvariants
import FiniteHilbert.RootPairs

/-!
# A split occurs exactly at a multiplicity of the source
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms
open scoped Classical

variable {d : ℕ} {u v : Vec d}

def Overlap (u v : Vec d) : Prop := ∃ k ∈ sizes u, k ∈ sizes v

theorem Overlap.symm (h : Overlap u v) : Overlap v u :=
  let ⟨k,hk,hk'⟩ := h
  ⟨k,hk',hk⟩

theorem split_counts (hn : ¬Constant v) (hp : SplitAt u v) :
    distinct v = 2 ∧ Overlap u v := by
  obtain ⟨j,c,hj,he⟩ := hp
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ v j := by
    by_contra! h
    exact hn fun a b ↦ (h a).trans (h b).symm
  have hic : v i = c := by
    exact (he i).trans (if_neg (fun ha ↦ hi ((he i).trans (if_pos ha))))
  have ha (k) : v k = v j ↔ u k = u j := by
    rw [he k]
    by_cases hk : u k = u j <;> simp [hk,hj.symm]
  have hb : block v j = block u j := by
    ext k
    rw [mem_block,mem_block,ha]
  refine ⟨two_of_pair hi.symm (fun a ↦ ?_),minor u j,mem_sizes.mpr ⟨j,rfl⟩,
    mem_sizes.mpr ⟨j,by simp only [minor,mult,hb]⟩⟩
  rw [he a,hic]
  split <;> simp

theorem matched_blocks {i j : Fin d} (he : mult u i = mult v j) :
    ∃ σ : Equiv.Perm (Fin d), ∀ k, u k = u i ↔ v (σ k) = v j := by
  let e := Finset.equivOfCardEq (s := block u i) (t := block v j) he
  refine ⟨e.extendSubtype,fun k ↦ ?_⟩
  rw [← mem_block,← mem_block]
  exact ⟨e.extendSubtype_mem k,fun h ↦ by_contra fun hn ↦ e.extendSubtype_not_mem k hn h⟩

theorem split_of_overlap (hv : distinct v = 2) (ho : Overlap u v) :
    ∃ σ : Equiv.Perm (Fin d), SplitAt u (v ∘ σ) := by
  obtain ⟨k,hk,hk'⟩ := ho
  obtain ⟨i,hi⟩ := mem_sizes.mp hk
  obtain ⟨j,hj⟩ := mem_sizes.mp hk'
  obtain ⟨a,ha⟩ := match_minor hv (hi.trans hj.symm)
  obtain ⟨σ,hσ⟩ := matched_blocks ha
  obtain ⟨b,hab,hc⟩ := pair_of_two hv a
  have hs : (v ∘ σ) i = v a := (hσ i).mp rfl
  refine ⟨σ,i,v b,by rw [hs]; exact hab,fun x ↦ ?_⟩
  rw [hs]
  split
  · exact (hσ x).mp (by assumption)
  exact (hc (σ x)).resolve_left (mt (hσ x).mpr (by assumption))

end FiniteHilbert.BinaryForms
