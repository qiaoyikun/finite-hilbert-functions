import FiniteHilbert.RootMaps

/-!
# Necessary conditions on a limit of ordered roots
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {u v : Vec d}

def Matches (f : End₂) (u v : Vec d) : Prop :=
  ∀ i, OnLine (f (tip (u i))) (v i)

def images (u : Vec d) : Set (Vec d) :=
  {v | ∃ g : GL₂, Matches g.toLinearMap u v}

theorem images.refl (u : Vec d) : u ∈ images u :=
  ⟨LinearEquiv.refl ℂ _,fun _ ↦ (mul_one _).symm⟩

theorem change_ne (g : GL₂) (a : ℂ) : g.toLinearMap (tip a) ≠ 0 :=
  fun h ↦ tip_ne a (g.injective (h.trans (map_zero g).symm))

theorem images.repeat_eq (h : v ∈ images u) {i j : Fin d} (he : u i = u j) :
    v i = v j := by
  obtain ⟨g,hg⟩ := h
  have hi := hg i
  rw [he] at hi
  exact line_unique (change_ne g _) hi (hg j)

def incidence (u v : Vec d) : End₂ →ₗ[ℂ] Vec d where
  toFun f i := f (tip (u i)) 1 - v i * f (tip (u i)) 0
  map_add' f g := by
    ext i
    simp only [LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' c f := by
    ext i
    simp only [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

theorem match_iff (f : End₂) (u v : Vec d) : Matches f u v ↔ incidence u v f = 0 := by
  simp only [Matches,OnLine,funext_iff,incidence,LinearMap.coe_mk,AddHom.coe_mk,
    Pi.zero_apply,sub_eq_zero]

theorem repeat_limit (h : Limit (images u) v) {i j : Fin d} (he : u i = u j) :
    v i = v j := by
  apply sub_eq_zero.mp
  exact h.test ((PolyOn.coord id i).sub (PolyOn.coord id j)) fun _ hy ↦
    sub_eq_zero.mpr (images.repeat_eq hy he)

theorem nonzero_match (h : Limit (images u) v) :
    ∃ f : End₂, f ≠ 0 ∧ Matches f u v := by
  simp_rw [match_iff]
  apply h.kernel (incidence u)
  · intro f i
    exact (PolyOn.const _ _).sub ((PolyOn.coord id i).mul (.const _ _))
  rintro w ⟨g,hg⟩
  refine ⟨g.toLinearMap,fun he ↦ ?_,(match_iff _ _ _).mp hg⟩
  exact change_ne g 0 (DFunLike.congr_fun he _)


def Constant (u : Vec d) : Prop := ∀ i j, u i = u j

/-- The entire exceptional fibre is a single block of equal factors. -/
def SplitAt (u v : Vec d) : Prop :=
  ∃ (j : Fin d) (c : ℂ), v j ≠ c ∧ ∀ i, v i = if u i = u j then v j else c

theorem ordered_limit (h : Limit (images u) v) :
    v ∈ images u ∨ Constant v ∨ SplitAt u v := by
  obtain ⟨f,hf,hm⟩ := nonzero_match h
  by_cases hs : Function.Surjective f
  · exact Or.inl ⟨LinearEquiv.ofBijective f
      ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,hm⟩
  right
  by_cases hc : Constant v
  · exact .inl hc
  right
  have hp : ∃ i, f (tip (u i)) ≠ 0 := by
    by_contra! he
    exact hc fun i j ↦ repeat_limit h (kernel_unique hf (he i) (he j))
  obtain ⟨i,hi⟩ := hp
  have dead (j) (hj : v j ≠ v i) : f (tip (u j)) = 0 := by
    by_contra hn
    exact hs (onto hj hn hi (hm j) (hm i))
  have ht : ∃ j, v j ≠ v i := by
    by_contra! he
    exact hc fun j k ↦ (he j).trans (he k).symm
  obtain ⟨j,hj⟩ := ht
  refine ⟨j,v i,hj,fun k ↦ ?_⟩
  split
  · exact repeat_limit h (by assumption)
  by_contra hn
  exact (by assumption : u k ≠ u j) (kernel_unique hf (dead k hn) (dead j hj))

end FiniteHilbert.BinaryForms
