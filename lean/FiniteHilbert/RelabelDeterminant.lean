import FiniteHilbert.CyclicDeterminantSection
import FiniteHilbert.ProfileReindex
import FiniteHilbert.PartitionNodes

/-! Move the determinant within its profile while keeping all Jordan partitions. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

theorem root_support (hl : valid L) (hu : Roots L u) :
    rootsOf L = BinaryForms.support u := by
  have he := (roots_transfer (roots_singles u)).mp hu
  change rootsOf L = Finset.univ.image u
  rw [← Diagonal.support]
  ext t
  rw [root_iff_total hl,root_iff_total (Diagonal.record u).pos,he]

theorem move_profile (hx : Represents L x) (hu : Roots L u) (hp : BinaryForms.SameProfile u v) :
    ∃ f : ℂ → ℂ, Set.InjOn f (rootsOf L) ∧ Roots (relabel L f) v := by
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨π,hπ⟩ := hp.reindex
  obtain ⟨ι,hi⟩ := positions (by omega) hx.properties.1.1 hu
  let f : ℂ → ℂ := (v ∘ π) ∘ ι
  have he : f ∘ u = v ∘ π := by
    funext i
    have ht : u i ∈ rootsOf L := by
      rw [root_support hx.properties.1.1 hu]
      exact BinaryForms.belongs u i
    exact (hπ _ _).mp (hi.at_root ht)
  refine ⟨f,?_,?_⟩
  · intro a ha b hb hab
    exact (hi.at_root ha).symm.trans (((hπ _ _).mpr hab).trans (hi.at_root hb))
  rw [roots_iff,expanded_relabel]
  apply ((roots_iff.mp hu).map f).trans
  rw [List.map_ofFn,he]
  exact π.ofFn_comp_perm v

def typeSet (n : ℕ) (L : Blocks ℂ) : Set (Classes [1,n,2]) :=
  {y | ∃ f : ℂ → ℂ, Set.InjOn f (rootsOf L) ∧ Represents (relabel L f) y}

theorem realize_profile (hx : Represents L x) (hu : Roots L u) (hp : BinaryForms.SameProfile u v) :
    ∃ f : ℂ → ℂ, Set.InjOn f (rootsOf L) ∧ Roots (relabel L f) v ∧
      ∃ y : Classes [1,n,2], Represents (relabel L f) y := by
  obtain ⟨f,hf,hv⟩ := move_profile hx hu hp
  exact ⟨f,hf,hv,(admissible_iff ((relabel_size _ _).trans hx.properties.2)).mp
    (relabel_admissible hx.properties.1 hf)⟩

end FiniteHilbert.Segre.Determinants
