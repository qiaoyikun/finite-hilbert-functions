import HilbertModality.TernaryOutputs
import Mathlib.Tactic.FinCases

/-!
# Eight pencils of ternary quadrics

We use the companion's input and output spaces V and W. Representatives
are ordered as in Fixed.pencils, in particular indices 5 and 6 are O₇
and O₆. The changes of basis act on the entire pair.
-/

noncomputable section
open HilbertModality HilbertModality.Conics Module
namespace FiniteHilbert.Pencils

def shape (i : Fin 8) : Pair
  | (x,y,z) => match i.val with
    | 0 => (x*y,x^2+y^2+z^2)
    | 1 => (x*y,x^2+z^2)
    | 2 => (x*y,z^2)
    | 3 => (x*y,y^2+x*z)
    | 4 => (x^2,y^2+x*z)
    | 5 => (x*y,x*z)
    | 6 => (x^2,y^2)
    | _ => (x^2,x*y)

def EquivPair (P Q : Pair) :=
  ∃ (g : V ≃ₗ[ℂ] V) (h : W ≃ₗ[ℂ] W), ∀ v, P (g v) = h (Q v)

def Weak (P Q : Pair) :=
  ∃ (g : V →ₗ[ℂ] V) (h : W →ₗ[ℂ] W), ∀ v, Q v = h (P (g v))

def Full (P : Pair) := ∀ f : W →ₗ[ℂ] ℂ, (∀ v, f (P v) = 0) → f = 0

variable {P Q R : Pair}

theorem expand_out {M : Type} [AddCommGroup M] [Module ℂ M] (f : W →ₗ[ℂ] M)
    (w : W) : f w = w.1 • f (1,0) + w.2 • f (0,1) := by
  rw [← map_smul,← map_smul,← map_add]
  simp [Prod.smul_mk,smul_eq_mul]

theorem full_iff :
    Full P ↔ ∀ a b : ℂ, (∀ v, a*(P v).1 + b*(P v).2 = 0) → a = 0 ∧ b = 0 := by
  constructor
  · intro h a b hh
    let f : W →ₗ[ℂ] ℂ := a • LinearMap.fst _ _ _ + b • LinearMap.snd _ _ _
    have hf := h f hh
    exact ⟨by simpa [f] using DFunLike.congr_fun hf (1,0),
      by simpa [f] using DFunLike.congr_fun hf (0,1)⟩
  intro h f hf
  obtain ⟨ha,hb⟩ := h (f (1,0)) (f (0,1)) (fun v ↦ by
    have hh := hf v
    rw [expand_out f] at hh
    simpa [smul_eq_mul,mul_comm] using hh)
  apply LinearMap.ext
  intro w
  rw [expand_out,ha,hb,smul_zero,smul_zero,add_zero,LinearMap.zero_apply]

namespace EquivPair

theorem refl (P) : EquivPair P P := ⟨.refl _ _,.refl _ _,fun _ ↦ rfl⟩

theorem symm (h : EquivPair P Q) : EquivPair Q P := by
  obtain ⟨g,k,h⟩ := h
  exact ⟨g.symm,k.symm,fun v ↦ by rw [LinearEquiv.eq_symm_apply,← h,g.apply_symm_apply]⟩

theorem trans (h : EquivPair P Q) (h' : EquivPair Q R) : EquivPair P R := by
  obtain ⟨g,k,h⟩ := h
  obtain ⟨g',k',h'⟩ := h'
  exact ⟨g'.trans g,k'.trans k,fun v ↦ by simp only [LinearEquiv.trans_apply,h,h']⟩

theorem weak (h : EquivPair P Q) : Weak P Q := by
  obtain ⟨g,k,h⟩ := h
  exact ⟨g.toLinearMap,k.symm.toLinearMap,fun v ↦ by simp [h]⟩

theorem full (h : EquivPair P Q) (hp : Full P) : Full Q := by
  obtain ⟨g,k,h⟩ := h
  intro f hf
  have hh : f.comp k.symm.toLinearMap = 0 := by
    apply hp
    intro v
    obtain ⟨u,rfl⟩ := g.surjective v
    simp [h,hf]
  apply LinearMap.ext
  intro v
  simpa using DFunLike.congr_fun hh (k v)

theorem of_move {f : V → V} {k : W → W} (hf : InvertibleMap f) (hk : InvertibleMap k)
    (h : ∀ x y z : ℂ, P (f (x,y,z)) = k (Q (x,y,z))) : EquivPair P Q := by
  obtain ⟨g,hg⟩ := hf
  obtain ⟨l,hl⟩ := hk
  exact ⟨g,l,fun ⟨x,y,z⟩ ↦ by rw [hg,hl,h]⟩

end EquivPair

theorem shape_full (i : Fin 8) : Full (shape i) := by
  apply full_iff.mpr
  intro a b h
  have h1 := h (1,0,0)
  have h2 := h (0,1,0)
  have h3 := h (0,0,1)
  have h4 := h (1,1,0)
  have h5 := h (1,0,1)
  fin_cases i <;> norm_num [shape] at h1 h2 h3 h4 h5 <;> simp_all

def Listed (P : Pair) := Full P → ∃ i, EquivPair P (shape i)

theorem EquivPair.listed (h : EquivPair P Q) (hq : Listed Q) : Listed P := by
  intro hp
  obtain ⟨i,hi⟩ := hq (h.full hp)
  exact ⟨i,h.trans hi⟩

theorem shape_listed (i : Fin 8) : Listed (shape i) := fun _ ↦ ⟨i,.refl _⟩

theorem first_zero (h : ∀ v, (P v).1 = 0) : Listed P := fun hp ↦
  False.elim (one_ne_zero ((full_iff.mp hp 1 0 (fun v ↦ by simp [h])).1))

theorem second_zero (h : ∀ v, (P v).2 = 0) : Listed P := fun hp ↦
  False.elim (one_ne_zero ((full_iff.mp hp 0 1 (fun v ↦ by simp [h])).2))

end FiniteHilbert.Pencils
