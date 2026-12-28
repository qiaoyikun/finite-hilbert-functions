import FiniteHilbert.IsomSpace
import FiniteHilbert.RadicalFrame

/-!
# Isomorphisms of unital local algebras in radical coordinates

Extension fixes the scalars, and restriction is computed by projecting
onto the radical summand. The two constructions are inverse on maps.
-/

noncomputable section
open HilbertModality FiniteHilbert.LawIsom
namespace FiniteHilbert.RadicalFrame

variable {d : ℕ} {A B : LocalModel} {b c : Law d}
  (F : RadicalFrame A b) (G : RadicalFrame B c)

def radicalMap (e : A.carrier ≃ₐ[ℂ] B.carrier) : Vec d →ₗ[ℂ] Vec d :=
  G.coord.comp (e.toLinearMap.comp F.f)

theorem map_radical (e : A.carrier ≃ₐ[ℂ] B.carrier) (u : Vec d) :
    G.f (F.radicalMap G e u) = e (F.f u) := by
  have h : e (F.f u) ∈ maximal B := by
    change ¬IsUnit (e (F.f u))
    have hn : ¬IsUnit (F.f u) := (F.mem _).mp ⟨u,rfl⟩
    exact fun h ↦ hn (by simpa using h.map e.symm)
  obtain ⟨v,hv⟩ := (G.mem _).mpr h
  change G.f (G.coord (e (F.f u))) = _
  rw [← hv,G.coord_f]

theorem radicalMap_bijective (e : A.carrier ≃ₐ[ℂ] B.carrier) :
    Function.Bijective (F.radicalMap G e) := by
  have hi : Function.Injective (F.radicalMap G e) := by
    intro u v h
    apply F.inj
    apply e.injective
    rw [← F.map_radical G, ← F.map_radical G e v, h]
  exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

def isoCoords (e : A.carrier ≃ₐ[ℂ] B.carrier) : Entries d := coords (F.radicalMap G e)

theorem isoCoords_mem (e : A.carrier ≃ₐ[ℂ] B.carrier) :
    F.isoCoords G e ∈ space b c := by
  constructor
  · change Function.Bijective (lin (coords _))
    rw [lin_coords]
    exact F.radicalMap_bijective G e
  intro u v
  rw [isoCoords,lin_coords]
  apply G.inj
  rw [F.map_radical,G.mul,F.map_radical,F.map_radical,F.mul,map_mul]

theorem isoCoords_injective : Function.Injective (F.isoCoords G) := by
  intro e f h
  have hm : F.radicalMap G e = F.radicalMap G f := by
    simpa only [isoCoords,lin_coords] using congrArg lin h
  apply AlgEquiv.ext
  intro x
  obtain ⟨s,u,rfl⟩ := F.decompose x
  rw [map_add,map_add,e.commutes,f.commutes,← F.map_radical G,← F.map_radical G f,hm]

def liftLinear (q : Vec d ≃ₗ[ℂ] Vec d) : A.carrier ≃ₗ[ℂ] B.carrier :=
  F.split.symm.trans (((LinearEquiv.refl ℂ ℂ).prodCongr q).trans G.split)

theorem liftLinear_apply (q : Vec d ≃ₗ[ℂ] Vec d) (s : ℂ) (u : Vec d) :
    F.liftLinear G q (algebraMap ℂ A.carrier s + F.f u) =
      algebraMap ℂ B.carrier s + G.f (q u) :=
  congrArg (((LinearEquiv.refl ℂ ℂ).prodCongr q).trans G.split)
    (F.split.symm_apply_apply (s,u))

theorem product_split (s t : ℂ) (u v : Vec d) :
    (algebraMap ℂ A.carrier s + F.f u) * (algebraMap ℂ A.carrier t + F.f v) =
      algebraMap ℂ A.carrier (s*t) + F.f (s • v + t • u + b u v) := by
  rw [map_mul,map_add,map_add,map_smul,map_smul,F.mul,Algebra.smul_def,Algebra.smul_def]
  ring

def liftIso (x : space b c) : A.carrier ≃ₐ[ℂ] B.carrier := by
  let q := equiv x.property.1
  refine AlgEquiv.ofLinearEquiv (F.liftLinear G q) ?_ ?_
  · simpa using F.liftLinear_apply G q 1 0
  intro a a'
  obtain ⟨s,u,rfl⟩ := F.decompose a
  obtain ⟨t,v,rfl⟩ := F.decompose a'
  have hm : q (b u v) = c (q u) (q v) := x.property.2 u v
  rw [F.product_split,F.liftLinear_apply,F.liftLinear_apply,F.liftLinear_apply,
    G.product_split,map_add q,map_add q,map_smul q,map_smul q,hm]

theorem liftIso_f (x : space b c) (u : Vec d) :
    F.liftIso G x (F.f u) = G.f (lin x.val u) := by
  simpa using F.liftLinear_apply G (equiv x.property.1) 0 u

theorem isoCoords_lift (x : space b c) : F.isoCoords G (F.liftIso G x) = x.val := by
  apply lin_injective
  rw [isoCoords,lin_coords]
  apply LinearMap.ext
  intro u
  apply G.inj
  rw [map_radical,liftIso_f]

def isoEquiv : (A.carrier ≃ₐ[ℂ] B.carrier) ≃ space b c where
  toFun e := ⟨F.isoCoords G e,F.isoCoords_mem G e⟩
  invFun := F.liftIso G
  left_inv e := F.isoCoords_injective G (F.isoCoords_lift G ⟨_,F.isoCoords_mem G e⟩)
  right_inv x := Subtype.ext (F.isoCoords_lift G x)

theorem isoCoords_range : Set.range (F.isoCoords G) = space b c :=
  Set.Subset.antisymm (Set.range_subset_iff.mpr (F.isoCoords_mem G))
    (fun x h ↦ ⟨_,F.isoCoords_lift G ⟨x,h⟩⟩)

end FiniteHilbert.RadicalFrame
