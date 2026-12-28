import FiniteHilbert.NestedDimension

/-! Choose a simultaneous splitting of two nested subspaces. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Compression

variable {k n r m : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {J : (Vec k × ℂ) →ₗ[ℂ] Vec n} {β : Vec n →ₗ[ℂ] Vec k}
  {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}

structure Complement (J : (Vec k × ℂ) →ₗ[ℂ] Vec n) (β : Vec n →ₗ[ℂ] Vec k)
    (P : Vec n →ₗ[ℂ] Vec k × ℂ) (ι : Vec r →ₗ[ℂ] Vec n) (π : Vec n →ₗ[ℂ] Vec r) : Prop where
  dim : n = r + 2*k + 1
  kill : ∀ a, π (J a) = 0
  section_eq : ∀ u, π (ι u) = u
  inside : ∀ u, β (ι u) = 0
  decompose : ∀ x, β x = 0 → x = J (P x) + ι (π x)

theorem complement_exists (hi : Function.Injective J) (hb : Function.Surjective β)
    (hj : ∀ p, β (J p) = 0) :
    ∃ (r : ℕ) (P : Vec n →ₗ[ℂ] Vec k × ℂ) (ι : Vec r →ₗ[ℂ] Vec n)
      (π : Vec n →ₗ[ℂ] Vec r), Complement J β P ι π := by
  obtain ⟨P,hP⟩ := J.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  have hp (a) : P (J a) = a := LinearMap.congr_fun hP a
  let W := LinearMap.ker (P.prod β)
  let r := finrank ℂ W
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Vec r) W (by simp [Vec,r])
  let ι := W.subtype.comp e.toLinearMap
  have he (u) : (P (ι u),β (ι u)) = (0,0) := (e u).property
  obtain ⟨Q,hQ⟩ := ι.exists_leftInverse_of_injective
    (ker_eq_bot.mpr (W.injective_subtype.comp e.injective))
  have hq (u) : Q (ι u) = u := LinearMap.congr_fun hQ u
  let π := Q.comp (LinearMap.id - J.comp P)
  refine ⟨r,P,ι,π,nested_dimension hp hb hj,?_,?_,fun u ↦ congrArg Prod.snd (he u),?_⟩
  · intro a
    change Q (J a - J (P (J a))) = 0
    rw [hp,sub_self,map_zero]
  · intro u
    change Q (ι u - J (P (ι u))) = u
    rw [show P (ι u) = 0 from congrArg Prod.fst (he u),map_zero,sub_zero,hq]
  intro x hx
  have hw : x - J (P x) ∈ W := by
    change (P (x - J (P x)),β (x - J (P x))) = (0,0)
    rw [map_sub,map_sub,hp,hx,hj,sub_self,sub_self]
  obtain ⟨u,hu⟩ := e.surjective ⟨_,hw⟩
  have hy : ι u = x - J (P x) := congrArg Subtype.val hu
  change x = J (P x) + ι (Q (x - J (P x)))
  rw [← hy,hq,hy,add_sub_cancel]

end FiniteHilbert.Segre.Compression
