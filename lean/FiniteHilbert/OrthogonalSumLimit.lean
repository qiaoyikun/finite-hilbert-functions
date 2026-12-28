import FiniteHilbert.AffineOrthogonalSum

/-! Transport ordered limits by orthogonal sum with an arbitrary fixed pair. -/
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
variable {x y : Classes [1,n,2]} {Z : Projection n 2}
variable {H' : Projection r 2}

theorem join_limit (e : Vec n ≃ₗ[ℂ] U × Vec r) (hf : ∀ a b, F a b = F b a)
    (h : SymSq.Fixed.Limit H H') :
    SymSq.Fixed.Limit (joinPair e hf H) (joinPair e hf H') := by
  have hm : Set.MapsTo (joinLaw e hf) (SymSq.Fixed.inputOrbit H)
      (SymSq.Fixed.inputOrbit (joinPair e hf H)) := by
    rintro _ ⟨g,rfl⟩
    rw [join_eq]
    let f := (e.trans ((LinearEquiv.refl ℂ U).prodCongr g)).trans e.symm
    apply SymSq.Fixed.of_congruent f
    intro x y
    simp only [join_apply,tensor_pull,LinearMap.id_apply,LinearEquiv.coe_coe,f,
      LinearEquiv.trans_apply,e.apply_symm_apply,LinearEquiv.prodCongr_apply,
      LinearEquiv.refl_apply]
  have hh := map_closure _ (join_poly e hf) hm h
  rwa [join_eq] at hh

end FiniteHilbert.Segre.Kronecker
