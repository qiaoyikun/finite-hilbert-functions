import FiniteHilbert.MarkSplitting

/-! The Galois group acts faithfully on the roots, preserving every multiplicity block. -/
noncomputable section
open HilbertModality hiding X
open FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments
open Parameters Descent
open scoped Classical
variable {d t m n : ℕ} {u : Vec d} {i j : Fin d} {z a b : ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d} {σ : ℂ ≃+* ℂ}
variable {P : ℕ → Prop} {c : Fin (d+1)}

def blockRoot (L : Subfield ℂ) (z : ↥(rootBlock u t P c)) : markField L u t P :=
  ⟨z.val,IntermediateField.subset_adjoin L (piece u t P : Set ℂ) (rootBlock_subset c z.property)⟩

variable (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
  (g : markField L u t P ≃ₐ[L] markField L u t P)

include hL in
theorem blockRoot_mem (z : ↥(rootBlock u t P c)) :
    (g (blockRoot L z)).val ∈ rootBlock u t P c := by
  letI := markField_finite hL t P
  obtain ⟨σ,hσ,he⟩ := extend_embedding ((markField L u t P).val.comp g.toAlgHom)
  obtain ⟨hp,hz⟩ := mem_rootBlock.mp z.property
  apply mem_rootBlock.mpr
  refine ⟨hp,?_⟩
  have h : σ z.val = (g (blockRoot L z)).val := he (blockRoot L z)
  rw [← h]
  exact level_action hL hσ hz

def blockPerm (c : Fin (d+1)) : Equiv.Perm ↥(rootBlock u t P c) :=
  let f : ↥(rootBlock u t P c) → ↥(rootBlock u t P c) :=
    fun z ↦ ⟨_,blockRoot_mem hL g z⟩
  have hf : Function.Injective f := by
    intro x y e
    have h : g (blockRoot L x) = g (blockRoot L y) := Subtype.ext
      (congrArg (fun z : ↥(rootBlock u t P c) ↦ z.val) e)
    exact Subtype.ext (congrArg (fun z : markField L u t P ↦ z.val) (g.injective h))
  Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

def markAction (t : ℕ) (P : ℕ → Prop) :
    (markField L u t P ≃ₐ[L] markField L u t P) →* (∀ c, Equiv.Perm ↥(rootBlock u t P c)) :=
  MonoidHom.mk' (M := markField L u t P ≃ₐ[L] markField L u t P)
    (G := ∀ c, Equiv.Perm ↥(rootBlock u t P c)) (fun g ↦ blockPerm hL g) (by
    intro f g
    funext c
    apply Equiv.ext
    intro z
    rfl)

theorem markAction_apply (c) (z : ↥(rootBlock u t P c)) :
    (markAction hL t P g c z).val = (g (blockRoot L z)).val := rfl

theorem markAction_injective (t : ℕ) (P : ℕ → Prop) :
    Function.Injective (markAction hL t P) := by
  intro f g he
  have h : f.toAlgHom = g.toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext L
    intro z hz
    obtain ⟨c,hc⟩ := rootBlock_cover hz
    exact Subtype.ext (congrArg (fun a : ∀ c, Equiv.Perm ↥(rootBlock u t P c) ↦
      (a c ⟨z,hc⟩).val) he)
  exact AlgEquiv.ext fun z ↦ DFunLike.congr_fun h z

end FiniteHilbert.Moments
