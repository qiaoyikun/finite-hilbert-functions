import FiniteHilbert.SegreTypePartition

/-! Move a regular Segre type to a finite grid of possible labels. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Determinants

open scoped Classical
open Collision
variable {H : HF} {n : ℕ} {L M : Blocks ℂ} {x y z : Classes [1,n,2]} {u v : Vec n}

def grid (n : ℕ) : Finset ℂ := Finset.univ.image (fun i : Fin n ↦ (i.val : ℂ))

theorem grid_card (n : ℕ) : (grid n).card = n := by
  have hi : Function.Injective (fun i : Fin n ↦ (i.val : ℂ)) := by
    intro i j h
    exact Fin.ext (Nat.cast_injective h)
  rw [grid,Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

theorem type_word (hx : Represents L x) :
    ∃ w : Alphabet (grid n) n, typeSet n L = typeSet n (recordOf w) ∧
      (rootsOf (recordOf w)).card = (rootsOf L).card ∧
      ∃ y : Classes [1,n,2], Represents (recordOf w) y := by
  obtain ⟨u,hu⟩ := hx.roots
  have hn := (admissible_size hx.properties.1).trans hx.properties.2.le
  obtain ⟨ι,hi⟩ := positions (by omega) hx.properties.1.1 hu
  let f : ℂ → ℂ := fun t ↦ ((ι t).val : ℂ)
  have hf : Set.InjOn f (rootsOf L) := by
    intro a ha b hb h
    have e : ι a = ι b := Fin.ext (Nat.cast_injective h)
    exact (hi.at_root ha).symm.trans ((congrArg u e).trans (hi.at_root hb))
  have hg : rootsOf (relabel L f) ⊆ grid n := by
    rw [relabel_roots]
    intro t ht
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_image.mpr ⟨ι a,Finset.mem_univ _,rfl⟩
  have hs := (relabel_size L f).trans hx.properties.2
  have hv := relabel_admissible hx.properties.1 hf
  obtain ⟨w,hw⟩ := (record_iff (show 0 < n by omega)).mpr ⟨hv.1,hg,hs⟩
  refine ⟨w,?_⟩
  rw [hw,relabel_roots,Finset.card_image_of_injOn hf]
  exact ⟨(type_relabel hf).symm,rfl,(admissible_iff hs).mp hv⟩

end FiniteHilbert.Segre.Determinants
