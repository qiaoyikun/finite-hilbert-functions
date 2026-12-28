import FiniteHilbert.SegrePairing
import FiniteHilbert.SegreSum

/-! An explicit symmetric form making each sum self-adjoint. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V} {L M : Blocks K}

def Admits (T : End K U) : Prop :=
  ∃ B : U →ₗ[K] Dual K U, Function.Injective B ∧
    (∀ x y, B x y = B y x) ∧ ∀ x y, B (T x) y = B x (T y)

theorem Admits.transfer (h : Admits T) (he : Similar T S) : Admits S := by
  obtain ⟨B,hi,hs,ht⟩ := h
  obtain ⟨e,he⟩ := he
  refine ⟨B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap,?_,fun _ _ ↦ hs _ _,?_⟩
  · intro x y hxy
    apply e.symm.injective
    apply hi
    apply LinearMap.ext
    intro z
    obtain ⟨v,rfl⟩ := e.symm.surjective z
    exact DFunLike.congr_fun hxy v
  intro x y
  obtain ⟨x,rfl⟩ := e.surjective x
  obtain ⟨y,rfl⟩ := e.surjective y
  simp only [compl₁₂_apply,LinearEquiv.coe_coe,← he,LinearEquiv.symm_apply_apply,ht]

theorem Admits.prod (h : Admits T) (k : Admits S) : Admits (T.prodMap S) := by
  obtain ⟨B,hi,hs,ht⟩ := h
  obtain ⟨C,hi',hs',ht'⟩ := k
  let P := B.compl₁₂ (fst K U V) (fst K U V) + C.compl₁₂ (snd K U V) (snd K U V)
  have hp (x y : U × V) : P x y = B x.1 y.1 + C x.2 y.2 := rfl
  refine ⟨P,?_,fun x y ↦ ?_,fun x y ↦ ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hz (y : U × V) : B x.1 y.1 + C x.2 y.2 = 0 := by rw [← hp,hx]; rfl
    apply Prod.ext
    · apply hi
      exact LinearMap.ext fun y ↦ by simpa using hz (y,0)
    apply hi'
    exact LinearMap.ext fun y ↦ by simpa using hz (0,y)
  · rw [hp,hp,hs,hs' x.2]
  rw [hp,hp,prodMap_apply,prodMap_apply]
  exact congrArg₂ (· + ·) (ht _ _) (ht' _ _)

theorem admits_block (t : K) (m : ℕ) : Admits (jordan t m) :=
  ⟨anti K m,anti_injective K m,anti_symm,anti_jordan t⟩

theorem transport (T : End K U) (e : U ≃ₗ[K] V) : Similar T (e.conj T) :=
  ⟨e,fun x ↦ by rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]⟩

end FiniteHilbert.Segre
