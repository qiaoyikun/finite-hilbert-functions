import FiniteHilbert.KroneckerForm

/-! Work with ordered congruence and orthogonal sums on arbitrary coordinate spaces. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}

def Congruent (F : PairMap U) (G : PairMap V) : Prop :=
  ∃ e : U ≃ₗ[ℂ] V, ∀ x y, F x y = G (e x) (e y)

theorem Congruent.refl (F : PairMap U) : Congruent F F :=
  ⟨LinearEquiv.refl ℂ _,fun _ _ ↦ rfl⟩

theorem Congruent.symm (h : Congruent F G) : Congruent G F := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,fun x y ↦ by rw [he,e.apply_symm_apply,e.apply_symm_apply]⟩

theorem Congruent.trans (h : Congruent F G) (h' : Congruent G D) : Congruent F D := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨e.trans g,fun x y ↦ (he x y).trans (hg _ _)⟩

def orth (F : PairMap U) (G : PairMap V) : PairMap (U × V) :=
  F.compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _) +
    G.compl₁₂ (LinearMap.snd ℂ _ _) (LinearMap.snd ℂ _ _)

theorem orth_apply (x y : U × V) : orth F G x y = F x.1 y.1 + G x.2 y.2 := rfl

theorem Congruent.sum {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {E : PairMap Z}
    (h : Congruent F G) (h' : Congruent D E) : Congruent (orth F D) (orth G E) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨e.prodCongr g,fun x y ↦ congrArg₂ (· + ·) (he x.1 y.1) (hg x.2 y.2)⟩

theorem split_iff :
    SplitBlock A k H ↔ Congruent (tensor A) (orth (block k) (tensor H)) := by
  simp only [SplitBlock,SplitsOff,Congruent,orth_apply,block_apply]

end FiniteHilbert.Segre.Kronecker
