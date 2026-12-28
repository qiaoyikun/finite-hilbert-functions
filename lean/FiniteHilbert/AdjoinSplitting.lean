import FiniteHilbert.AdjoinStabilizer

/-! Independent infinitesimal variations on the original and the new generators. -/
noncomputable section
open HilbertModality Module FiniteHilbert.OrbitParam
namespace FiniteHilbert.SymSq

variable {m n q : ℕ} {A : Projection n q} {f : Vec m →ₗ[ℂ] Vec n}
    {g : Vec n →ₗ[ℂ] Vec m}

def variations (A : Projection n q) (f : Vec m →ₗ[ℂ] Vec n) (g : Vec n →ₗ[ℂ] Vec m) :
    Endom m →ₗ[ℂ] (Endom n ⧸ stabilizer (LinearMap.ker A)) ×
      (LinearMap.ker f →ₗ[ℂ] LinearMap.range (tensor A)) where
  toFun T := ((stabilizer (LinearMap.ker A)).mkQ (f.comp (T.comp g)),
    (tensor A).rangeRestrict.comp ((f.comp T).comp (LinearMap.ker f).subtype))
  map_add' T U := by
    simp only [LinearMap.add_comp,LinearMap.comp_add,map_add,Prod.mk_add_mk]
  map_smul' c T := by
    simp only [LinearMap.smul_comp,LinearMap.comp_smul,map_smul,RingHom.id_apply,Prod.smul_mk]

theorem variations_surj (A : Projection n q) (h : ∀ x, f (g x) = x) :
    Function.Surjective (variations A f g) := by
  rintro ⟨w,L⟩
  obtain ⟨R,rfl⟩ := (stabilizer (LinearMap.ker A)).mkQ_surjective w
  letI := Module.Free.of_divisionRing ℂ ↥(LinearMap.range (tensor A))
  obtain ⟨s,hs⟩ := (tensor A).rangeRestrict.exists_rightInverse_of_surjective
    (tensor A).range_rangeRestrict
  let P : Vec m →ₗ[ℂ] LinearMap.ker f :=
    (LinearMap.id - g.comp f).codRestrict _ (by
      intro x
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
        map_sub,h,sub_self])
  have hp (x : Vec n) : P (g x) = 0 := by
    apply Subtype.ext
    change g x - g (f (g x)) = 0
    rw [h,sub_self]
  have hq (z : LinearMap.ker f) : P z.val = z := by
    apply Subtype.ext
    change z.val - g (f z.val) = z.val
    rw [LinearMap.mem_ker.mp z.property,map_zero,sub_zero]
  let T := g.comp (R.comp f + s.comp (L.comp P))
  refine ⟨T,Prod.ext ?_ ?_⟩
  · have ht : f.comp (T.comp g) = R := by
      apply LinearMap.ext
      intro x
      simp only [T,LinearMap.comp_apply,h,LinearMap.add_apply,hp,map_zero,add_zero]
    change (stabilizer _).mkQ (f.comp (T.comp g)) = _
    rw [ht]
  apply LinearMap.ext
  intro z
  change (tensor A).rangeRestrict (f (T z.val)) = L z
  simp only [T,LinearMap.comp_apply,h,LinearMap.add_apply,hq,LinearMap.mem_ker.mp z.property,
    map_zero,zero_add]
  exact DFunLike.congr_fun hs _

set_option maxHeartbeats 550000 in
theorem variations_ker (ha : Function.Surjective A) (h : ∀ x, f (g x) = x) :
    LinearMap.ker (variations A f g) = stabilizer (LinearMap.ker (pull A f LinearMap.id)) := by
  apply Submodule.ext
  intro T
  rw [LinearMap.mem_ker,stabilizer_pull ha h]
  change (_,_) = ((0,0) : _ × _) ↔ _
  rw [Prod.mk.injEq,← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine and_congr_right fun _ ↦ ⟨?_,?_⟩
  · intro he z hz
    have e := DFunLike.congr_fun he (⟨z,hz⟩ : LinearMap.ker f)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,LinearMap.zero_apply] at e
    exact congrArg (fun p : LinearMap.range (tensor A) ↦ p.val) e
  intro hk
  exact LinearMap.ext fun z ↦ Subtype.ext (hk z.val z.property)

def quotientVariations {U V X Y : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (F : U →ₗ[ℂ] V × (X →ₗ[ℂ] Y)) (hF : Function.Surjective F) {S : Submodule ℂ U}
    (hK : LinearMap.ker F = S) : (U ⧸ S) ≃ₗ[ℂ] V × (X →ₗ[ℂ] Y) :=
  (Submodule.quotEquivOfEq _ _ hK.symm).trans (F.quotKerEquivOfSurjective hF)

set_option maxHeartbeats 510000 in
def variationsEquiv (ha : Function.Surjective A) (h : ∀ x, f (g x) = x) :
    (Endom m ⧸ stabilizer (LinearMap.ker (pull A f LinearMap.id))) ≃ₗ[ℂ]
      (Endom n ⧸ stabilizer (LinearMap.ker A)) ×
      (LinearMap.ker f →ₗ[ℂ] LinearMap.range (tensor A)) :=
  quotientVariations (U := Endom m) (V := Endom n ⧸ stabilizer (LinearMap.ker A))
    (X := LinearMap.ker f) (Y := LinearMap.range (tensor A)) (variations A f g)
    (variations_surj (f := f) (g := g) A h) (variations_ker (A := A) (f := f) (g := g) ha h)

end FiniteHilbert.SymSq
