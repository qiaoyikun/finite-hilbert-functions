import FiniteHilbert.SupportSection
import FiniteHilbert.SegreScoreChange

/-! Put a regular specialization back on the finite support of a fixed representative. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}

theorem projective_rep {a b c d : ℂ} (hx : Represents L x) (hd : a*d-b*c ≠ 0)
    (hp : ∀ t ∈ rootsOf L, a+b*t ≠ 0) : Represents (relabel L (move a b c d)) x := by
  have hi : Set.InjOn (move a b c d) (rootsOf L) :=
    fun _ hs _ ht ↦ (Segre.move_inj hd (hp _ hs) (hp _ ht)).mp
  have he : Match L (relabel L (move a b c d)) :=
    ⟨a,b,c,d,hd,fun _ hz ↦ hp _ (in_support hz),List.Perm.refl _⟩
  obtain ⟨y,hy⟩ := (admissible_iff (he.size_eq.symm.trans hx.properties.2)).mp
    (relabel_admissible hx.properties.1 hi)
  rwa [(hx.eq_iff hy).mpr he]

theorem relabel_roots (L : Blocks ℂ) (f : ℂ → ℂ) :
    rootsOf (relabel L f) = (rootsOf L).image f := by
  ext t
  simp [rootsOf,relabel,Function.comp_def]

theorem normalized_support (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) :
    ∃ N, Represents N y ∧ rootsOf N ⊆ rootsOf L := by
  obtain ⟨R,hr,he⟩ := ranked_exists hx.properties.1.1
  obtain ⟨f,hf,hd⟩ := (hr.regular_iff he hx hy).mp h
  have hs := hr.support he hy.properties.1.1 (hx.properties.2.trans hy.properties.2.symm) hd
  obtain ⟨a,b,c,d,hdet,hg⟩ := hf.section_on (roots_nonempty hx)
  have hp : ∀ t ∈ rootsOf M, a+b*t ≠ 0 := by
    rw [← hs]
    exact Finset.forall_mem_image.mpr fun t ht ↦ (hg t ht).1
  refine ⟨_,projective_rep (c := c) (d := d) hy hdet hp,?_⟩
  rw [relabel_roots,← hs]
  intro s ht
  obtain ⟨_,h₁,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨t,h₂,rfl⟩ := Finset.mem_image.mp h₁
  exact (hg t h₂).2.1

end FiniteHilbert.Segre.Collision
