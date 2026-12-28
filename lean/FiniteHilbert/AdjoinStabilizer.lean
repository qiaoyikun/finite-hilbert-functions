import FiniteHilbert.AdjoinGenerators
import FiniteHilbert.QuadraticStabilizer

/-! The infinitesimal stabilizer after adding generators that vanish in every product. -/
noncomputable section
open HilbertModality Module FiniteHilbert.OrbitParam
namespace FiniteHilbert.SymSq

variable {m n q : ℕ} {A : Projection n q} {f : Vec m →ₗ[ℂ] Vec n}
    {g : Vec n →ₗ[ℂ] Vec m}

theorem stabilizer_iff_tensor (ha : Function.Surjective A) (T : Endom n) :
    T ∈ stabilizer (LinearMap.ker A) ↔
      ∃ S : Endom q, ∀ x y, S (tensor A x y) = tensor A (T x) y + tensor A x (T y) := by
  constructor
  · intro ht
    obtain ⟨S,hS⟩ := descends ha ht
    refine ⟨S,fun x y ↦ ?_⟩
    simpa only [tensor_apply,action_mul,map_add] using hS (mul n x y)
  rintro ⟨S,hS⟩
  have he : S.comp A = A.comp (action T) := by
    apply hom_ext
    intro x y
    rw [LinearMap.comp_apply,LinearMap.comp_apply,action_mul,map_add]
    exact hS x y
  intro z hz
  change A (action T z) = 0
  rw [← LinearMap.comp_apply,← he,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]

theorem stabilizer_pull (ha : Function.Surjective A) (h : ∀ x, f (g x) = x)
    (T : Endom m) :
    T ∈ stabilizer (LinearMap.ker (pull A f LinearMap.id)) ↔
      f.comp (T.comp g) ∈ stabilizer (LinearMap.ker A) ∧
      ∀ z ∈ LinearMap.ker f, tensor A (f (T z)) = 0 := by
  rw [stabilizer_iff_tensor (split_surj ha h),stabilizer_iff_tensor ha]
  simp only [tensor_pull,LinearMap.id_apply,LinearMap.comp_apply]
  constructor
  · rintro ⟨S,hs⟩
    refine ⟨⟨S,fun x y ↦ by simpa only [h] using hs (g x) (g y)⟩,?_⟩
    intro z hz
    apply LinearMap.ext
    intro y
    simpa [h,LinearMap.mem_ker.mp hz,eq_comm] using hs z (g y)
  rintro ⟨⟨S,hs⟩,hk⟩
  have he (z : Vec m) : tensor A (f (T (g (f z)))) = tensor A (f (T z)) := by
    have ht := hk (g (f z) - z) (by rw [LinearMap.mem_ker,map_sub,h,sub_self])
    rwa [map_sub,map_sub,map_sub,sub_eq_zero] at ht
  refine ⟨S,fun x y ↦ ?_⟩
  rw [hs,he,tensor_symm A (f x),he,tensor_symm A _ (f x)]

end FiniteHilbert.SymSq
