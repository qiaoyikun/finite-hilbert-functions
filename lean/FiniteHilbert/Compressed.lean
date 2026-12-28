import FiniteHilbert.QuadraticLocus
import FiniteHilbert.Specialization

/-!
# Compression to the symmetric square

Insert fixed lifts of the generators and read off coordinates in the
square of the radical. A surjective compression preserves the class.
The two changes of coordinates are complementary blocks of mutually
inverse matrices, so the second being invertible forces the first to
be invertible as well.
-/

noncomputable section
open HilbertModality HilbertModality.Quad Module
namespace FiniteHilbert.SymSq

variable {n q : ℕ}

def compressed (n q : ℕ) (z : Law (n+q)) : Projection n q :=
  let f := (z.compl₁₂ (left n q) (left n q)).compr₂ (back n q)
  lift ((2:ℂ)⁻¹ • (f+f.flip)) fun a b ↦ by
    simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.flip_apply,add_comm]

theorem compressed_sq (z : Law (n+q)) (x) :
    compressed n q z (mul n x x) = back n q (z (left n q x) (left n q x)) := by
  simp only [compressed,lift_mul,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.flip_apply,LinearMap.compr₂_apply,LinearMap.compl₁₂_apply]
  rw [← two_smul ℂ,inv_smul_smul₀ two_ne_zero]

theorem compressed_poly (n q : ℕ) (x : Space n) (i : Fin q) :
    PolyOn lawCoordinates (fun z ↦ compressed n q z x i) := by
  let C : Law (n+q) →ₗ[ℂ] Projection n q :=
    { toFun := compressed n q
      map_add' := by
        intro a b
        apply squares_ext
        intro y
        simp [compressed_sq]
      map_smul' := by
        intro a b
        apply squares_ext
        intro y
        simp [compressed_sq] }
  exact law_linear ((LinearMap.proj i).comp ((LinearMap.applyₗ x).comp C))

theorem compressed_law (A : Projection n q) : compressed n q (law A) = A := by
  apply squares_ext
  intro y
  rw [compressed_sq,law_apply,front_left,back_right]

/-- Both diagonal blocks are invertible once compression has full rank.
They are complementary blocks of mutually inverse matrices. -/
theorem compressed_ker_iff {A : Projection n q} {z} (hz : z ∈ lawOrbit (law A))
    (hs : Function.Surjective (compressed n q z)) :
    ∃ g : Vec n ≃ₗ[ℂ] Vec n, ∀ x, compressed n q z x = 0 ↔ A (act g x) = 0 := by
  obtain ⟨g,hg⟩ := hz
  let G := (front n q).comp (g.symm.toLinearMap.comp (left n q))
  let H := (back n q).comp (g.toLinearMap.comp (right n q))
  have he : compressed n q z = H.comp (A.comp (symMap G)) := by
    apply squares_ext
    intro x
    have hu (u) : z u u = g (law A (g.symm u) (g.symm u)) := by
      rw [hg,g.apply_symm_apply]
    simp only [compressed_sq,hu,law_apply,LinearMap.comp_apply,symMap_mul]
    rfl
  have hi : Function.Injective H := by
    apply LinearMap.injective_iff_surjective.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact ⟨A (symMap G x),by rw [he];rfl⟩
  have hj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    let v := g.symm (left n q x)
    have hv := decompose n q v
    rw [show front n q v = 0 from hx,map_zero,zero_add] at hv
    have hw : g (right n q (back n q v)) = left n q x := by
      rw [hv];exact g.apply_symm_apply _
    have hb : back n q v = 0 := by
      apply hi
      rw [map_zero]
      change back n q (g (right n q (back n q v))) = 0
      rw [hw,back_left]
    rw [hb,map_zero,map_zero] at hw
    rw [← front_left n q x,← hw,map_zero]
  refine ⟨LinearEquiv.ofBijective G ⟨hj,LinearMap.injective_iff_surjective.mp hj⟩,fun x ↦ ?_⟩
  rw [he,LinearMap.comp_apply,map_eq_zero_iff H hi]
  rfl

theorem compressed_section {z : Law (n+q)} (hz : z ∈ X [1,n,q])
    (hs : Function.Surjective (compressed n q z)) : law (compressed n q z) ∈ lawOrbit z := by
  obtain ⟨A,ha,ho⟩ := exists_projection hz
  obtain ⟨g,hg⟩ := compressed_ker_iff ho hs
  exact lawOrbit_symm (lawOrbit_trans (orbit_of_ker hs ha g hg) ho)

end FiniteHilbert.SymSq
