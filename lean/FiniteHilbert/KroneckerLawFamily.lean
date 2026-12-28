import FiniteHilbert.AffineOrthogonalSum
import FiniteHilbert.SingularBlockCost

/-! Choose one polynomial family realizing all residual pairs for a list. -/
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

theorem block_chart (hd : n = r + 2*k+1) :
    Nonempty (Vec n ≃ₗ[ℂ] ChainSpace k × Vec r) := by
  refine ⟨LinearEquiv.ofFinrankEq (R := ℂ) _ _ ?_⟩
  rw [finrank_prod,chain_dim]
  simp only [Vec,finrank_pi,Fintype.card_fin]
  omega

theorem poly_laws_comp {d a b : ℕ} {f : Law d → Law a} {g : Law a → Law b}
    (hf : ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i))
    (hg : ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (g z) i))
    (i : LawIndex b) : PolyOn lawCoordinates (fun z ↦ lawCoordinates (g (f z)) i) := by
  obtain ⟨p,hp⟩ := hg i
  exact (PolyOn.eval (y := fun z ↦ lawCoordinates (f z)) hf p).congr (fun z ↦ (hp _).symm)

theorem list_family (hd : n = r + blockSize L) :
    ∃ f : Law (r+2) → Law (n+2),
      (∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i)) ∧
      ∀ H : Projection r 2, ¬ SingularPencil.Singular H →
        ∃ A : Projection n 2, Compression.Decomposition A L H ∧ f (law H) = law A := by
  induction L generalizing n with
  | nil =>
    rw [cost_zero.mpr rfl,add_zero] at hd
    subst n
    exact ⟨id,fun i ↦ PolyOn.coord _ i,fun H h ↦ ⟨H,.done h,rfl⟩⟩
  | cons k L ih =>
    rw [cost_cons] at hd
    obtain ⟨f,hf,he⟩ := ih rfl
    obtain ⟨e⟩ := block_chart (n := n) (r := r + blockSize L) (k := k) (by omega)
    refine ⟨joinLaw e block_symm ∘ f,poly_laws_comp (f := f) (g := joinLaw e block_symm) hf
      (join_poly e block_symm),fun H h ↦ ?_⟩
    obtain ⟨B,hB,eq⟩ := he H h
    exact ⟨_,.step (split_iff.mpr (join_congruent e block_symm B)) hB,by
      rw [Function.comp_apply,eq,join_eq]⟩

end FiniteHilbert.Segre.Kronecker
