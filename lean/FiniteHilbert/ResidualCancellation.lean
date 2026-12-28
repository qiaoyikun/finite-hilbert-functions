import FiniteHilbert.RecoverFromRelations

/-! Any two recovered pairs with zero common radical are congruent. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}
variable {p : ℕ}

theorem Recovers.unique (hg : Recovers F G p) (hd : Recovers F D p)
    (hi : Function.Injective G) (hj : Function.Injective D) :
    Congruent G D := by
  obtain ⟨q,s,hs,hq,hr⟩ := hg
  obtain ⟨r,t,ht,ht',hr'⟩ := hd
  have he (v w) : G v w = D (r (s v)) (r (s w)) := by
    rw [← hr' _ (hs _) _ (hs _),hr _ (hs _) _ (hs _),hq,hq]
  have he' (v w) : D v w = G (q (t v)) (q (t w)) := by
    rw [← hr _ (ht _) _ (ht _),hr' _ (ht _) _ (ht _),ht',ht']
  let e : V ≃ₗ[ℂ] W :=
    { toFun v := r (s v)
      invFun w := q (t w)
      left_inv v := by
        apply hi
        refine LinearMap.ext fun y ↦ ?_
        have hh := hr _ (ht (r (s v))) _ (hs y)
        rw [hq,hr' _ (ht _) _ (hs _),ht'] at hh
        exact hh.symm.trans (he v y).symm
      right_inv w := by
        apply hj
        refine LinearMap.ext fun z ↦ ?_
        have hh := hr' _ (hs (q (t w))) _ (ht z)
        rw [ht',hr _ (hs _) _ (ht _),hq] at hh
        exact hh.symm.trans (he' w z).symm
      map_add' _ _ := by rw [map_add,map_add]
      map_smul' _ _ := by rw [map_smul,map_smul]; rfl }
  exact ⟨e,he⟩

end FiniteHilbert.Segre.Kronecker
