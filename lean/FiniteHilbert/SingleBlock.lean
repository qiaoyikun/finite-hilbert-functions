import FiniteHilbert.MarkGalois

/-! Remove the trivial symmetric groups if only one multiplicity occurs. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {P : ℕ → Prop} {c : Fin (d+1)}

variable (ht : Separates u t) (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
  (hu : IndependentSupport k u) (hK : L ≤ coefficientField k u)

def singleBlock (t : ℕ) (h : ∀ i, P (mult u i) → mult u i = c.val) :
    (∀ m, Equiv.Perm ↥(rootBlock u t P m)) ≃* Equiv.Perm ↥(rootBlock u t P c) :=
  MulEquiv.ofBijective (Pi.evalMonoidHom (fun m ↦ Equiv.Perm ↥(rootBlock u t P m)) c) (by
    refine ⟨?_,Function.surjective_eval c⟩
    intro f g he
    change f c = g c at he
    funext m
    apply Equiv.ext
    intro z
    obtain ⟨hp,hz⟩ := mem_rootBlock.mp z.property
    obtain ⟨i,hi,_⟩ := mem_level_iff.mp hz
    have e : m = c := Fin.ext (hi.symm.trans (h i (hi.symm ▸ hp)))
    subst m
    rw [he])

def oneWeightGalois (h : ∀ i, P (mult u i) → mult u i = c.val) :
    (markField L u t P ≃ₐ[L] markField L u t P) ≃* Equiv.Perm ↥(rootBlock u t P c) :=
  (markGalois hL ht hu hK P).trans (singleBlock t h)

theorem oneWeightGalois_apply (h : ∀ i, P (mult u i) → mult u i = c.val)
    (g : markField L u t P ≃ₐ[L] markField L u t P) (z : ↥(rootBlock u t P c)) :
    (oneWeightGalois ht hL hu hK h g z).val = (g (blockRoot L z)).val := rfl

end FiniteHilbert.Moments
