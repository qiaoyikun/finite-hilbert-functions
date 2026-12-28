import FiniteHilbert.MonotoneCuts

/-! An injective allowed map is projective on the support. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Collision

open scoped Classical
open Deformation
variable {n : ℕ} {x y z : Classes [1,n,2]} {L M N : Blocks ℂ}
  {rows other mid : List (Blocks ℂ)} {f : ℂ → ℂ} {a b c t : ℂ}
open BinaryForms
variable {u v : Vec n}

theorem tuple_support (hu : Roots L u) (i : Fin n) : u i ∈ rootsOf L := by
  by_contra ht
  have hp : Avoids L (-u i) 1 := by
    intro z hz
    have he : z.1 ≠ u i := by
      intro he
      exact ht (he ▸ in_support hz)
    simpa only [one_mul,neg_add_eq_sub] using sub_ne_zero.mpr he
  have hn := product_ne hp
  rw [hu] at hn
  exact hn (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))

theorem Allowed.image_of_inj (hf : Allowed L f) (hi : Set.InjOn f (rootsOf L))
    (hu : Roots L u) : f ∘ u ∈ BinaryForms.images u := by
  rcases hf with ⟨a,b,c,d,h,p,rfl⟩ | ⟨a,b,c,rfl⟩
  · exact move_image hu h p
  have hs : SameBlocks u (BinaryForms.exception a b c ∘ u) := fun i j ↦
    (hi.eq_iff (tuple_support hu i) (tuple_support hu j)).symm
  apply (descent (RingHom.id ℂ) u _).mpr
  apply mobius_of_few hs
  rintro ⟨i,j,k,ht⟩
  obtain ⟨hij,hik,hjk⟩ := hs.triple ht
  simp only [Function.comp_apply,BinaryForms.exception] at hij hik hjk
  split_ifs at hij hik hjk <;> simp_all only [ne_eq,not_true_eq_false]

end FiniteHilbert.Segre.Collision
