import FiniteHilbert.SingleBlock
import FiniteHilbert.IndependentSimple

/-! A simple independent divisor of degree at least five gives the natural
symmetric group on its indices, with the action read off on the marked equation. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}

variable (ht : Separates u t) (hs : 5 ≤ d) (hu : AlgebraicIndependent k u)

def simpleRootEquiv : Fin d ≃ ↥(rootBlock u t (fun _ ↦ True) ⟨1,by omega⟩) :=
  let f : Fin d → ↥(rootBlock u t (fun _ ↦ True) ⟨1,by omega⟩) := fun i ↦
    ⟨sample u t i,mem_rootBlock.mpr
      ⟨trivial,mem_level_iff.mpr ⟨i,simple_mult hu.injective i,rfl⟩⟩⟩
  Equiv.ofBijective f (by
    constructor
    · intro i j e
      have hi : IndependentSupport k u := hu.coe_range
      have h : 5 ≤ distinct u := hs.trans_eq (simple_support hu.injective).symm
      exact hu.injective ((hi.vector_eq h).mp
        ((separates_iff ht i j).mp (congrArg Subtype.val e)))
    intro z
    obtain ⟨i,_,he⟩ := mem_level_iff.mp (mem_rootBlock.mp z.property).2
    exact ⟨i,Subtype.ext he⟩)

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L) (hK : L ≤ coefficientField k u)

def simpleGalois :
    (markField L u t (fun _ ↦ True) ≃ₐ[L] markField L u t (fun _ ↦ True)) ≃* Equiv.Perm (Fin d) :=
  let e := simpleRootEquiv ht hs hu
  (oneWeightGalois ht hL hu.coe_range hK (P := fun _ ↦ True) (c := ⟨1,by omega⟩)
    (fun i _ ↦ simple_mult hu.injective i)).trans (Equiv.Perm.permCongrHom e.symm)

theorem simpleGalois_apply
    (g : markField L u t (fun _ ↦ True) ≃ₐ[L] markField L u t (fun _ ↦ True)) (i : Fin d) :
    sample u t (simpleGalois ht hs hu hL hK g i) =
      (g (blockRoot L (simpleRootEquiv ht hs hu i))).val := by
  let e := simpleRootEquiv ht hs hu
  let p := oneWeightGalois ht hL hu.coe_range hK (P := fun _ ↦ True)
    (c := ⟨1,by omega⟩) (fun i _ ↦ simple_mult hu.injective i) g
  change (e (e.symm (p (e i)))).val = _
  rw [e.apply_symm_apply]
  rfl

include ht hs hu hL hK in
theorem simple_splitting_degree :
    Module.finrank L (markField L u t (fun _ ↦ True)) = d.factorial := by
  rw [← markAut_card hL,Nat.card_congr (simpleGalois ht hs hu hL hK).toEquiv,
    Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]

end FiniteHilbert.Moments
