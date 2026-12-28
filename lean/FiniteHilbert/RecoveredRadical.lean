import FiniteHilbert.SharpOrthogonalDefect
import FiniteHilbert.RecoveredSubspaceDimension
import FiniteHilbert.SingularBlockCost

/-! Locate a large radical inside the recovered common complement. -/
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
variable {b : ℕ}
variable {p : ℕ}
variable {T E : Submodule ℂ (Vec n)}

abbrev recoveredSpace (A : Projection n 2) := rowPerp (tensor A) ((n+1)/2)

theorem recovered_codim (h : Compression.Decomposition A L H) :
    finrank ℂ (recoveredSpace A) + L.sum = finrank ℂ (Vec n) := by
  simpa only [Vec,finrank_pi,Fintype.card_fin] using
    (perp_dimension (p := (n+1)/2) h (by omega))

theorem recovered_radical (h : Compression.Decomposition A L H) :
    ∃ J : Submodule ℂ (Vec n), J ≤ recoveredSpace A ∧ L.length + L.sum ≤ finrank ℂ J ∧
      OrthogonalTo (tensor A) J.subtype (recoveredSpace A) := by
  let I := recoveredSpace A
  obtain ⟨q,_,_,_,he⟩ := recover_half h
  let f := q.domRestrict I
  let K := ker f
  refine ⟨K.map I.subtype,?_,?_,?_⟩
  · rintro _ ⟨v,_,rfl⟩
    exact v.property
  · rw [← (Submodule.equivMapOfInjective I.subtype I.subtype_injective K).finrank_eq]
    have hd := h.size_eq
    rw [cost_eq] at hd
    have hi : finrank ℂ I + L.sum = n := perp_dimension h (by omega)
    have hf := f.finrank_range_add_finrank_ker
    have hb : finrank ℂ (LinearMap.range f) ≤ r :=
      (LinearMap.range f).finrank_le.trans (by simp [Vec])
    change _ ≤ finrank ℂ (ker f)
    omega
  rintro ⟨_,⟨v,hv,rfl⟩⟩ y hy
  change tensor A v.val y = 0
  have hz : q v.val = 0 := hv
  rw [he _ v.property _ hy,hz,map_zero,LinearMap.zero_apply]

end FiniteHilbert.Segre.Kronecker
