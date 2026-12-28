import FiniteHilbert.PolynomialVariation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.CharZero.Infinite
import HilbertModality.LawCoordinates

/-! Calculus for the companion project's unbundled polynomial coordinates. -/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Tangent
variable {ι κ : Type} {x h : ι → ℂ}

/-- A polynomial function with prescribed derivative along h at x. -/
def Varies (x h : ι → ℂ) (f : (ι → ℂ) → ℂ) (v : ℂ) : Prop :=
  ∃ p : Polys ι, (∀ t, f t = MvPolynomial.eval t p) ∧ direction x h p = v

namespace Varies

variable {f g : (ι → ℂ) → ℂ} {a b : ℂ}

theorem unique (hf : Varies x h f a) (hg : Varies x h f b) : a = b := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  rw [MvPolynomial.funext (fun t ↦ (hp t).symm.trans (hq t))]

theorem congr (hf : Varies x h f a) (he : ∀ t, f t = g t) : Varies x h g a :=
  (funext he : f = g) ▸ hf

theorem const (a : ℂ) : Varies x h (fun _ ↦ a) 0 :=
  ⟨MvPolynomial.C a,fun _ ↦ (MvPolynomial.eval_C _).symm,direction_C x h a⟩

theorem coord (i : ι) : Varies x h (fun t ↦ t i) (h i) :=
  ⟨MvPolynomial.X i,fun _ ↦ (MvPolynomial.eval_X _).symm,direction_X x h i⟩

theorem add (hf : Varies x h f a) (hg : Varies x h g b) :
    Varies x h (fun t ↦ f t + g t) (a+b) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p+q,fun t ↦ by simp only [map_add,hp,hq],direction_add _ _ _ _⟩

theorem mul (hf : Varies x h f a) (hg : Varies x h g b) :
    Varies x h (fun t ↦ f t * g t) (f x * b + a * g x) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨p*q,fun t ↦ by simp only [map_mul,hp,hq],by rw [direction_mul,hp,hq]⟩

theorem sum [Fintype κ] {F : (ι → ℂ) → κ → ℂ} {A : κ → ℂ}
    (hv : ∀ j, Varies x h (fun t ↦ F t j) (A j)) :
    Varies x h (fun t ↦ ∑ j, F t j) (∑ j, A j) := by
  classical
  suffices ∀ s : Finset κ, Varies x h (fun t ↦ ∑ j ∈ s, F t j) (∑ j ∈ s, A j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (const (x := x) (h := h) 0)
  | insert j s hj ih => simpa only [Finset.sum_insert hj] using (hv j).add ih

theorem linear {d : ℕ} (v : Vec d) (f : Vec d →ₗ[ℂ] ℂ) :
    (∑ i, v i * f (basisVector i)) = f v := by
  have he : ∑ i, v i • basisVector i = v := by
    simpa only [Pi.basisFun_repr,Pi.basisFun_apply,basisVector] using
      (Pi.basisFun ℂ (Fin d)).sum_repr v
  conv_rhs => rw [← he]
  simp only [map_sum,map_smul,smul_eq_mul]

theorem apply_linear {d : ℕ} {u : (ι → ℂ) → Vec d} {v : Vec d}
    {L : (ι → ℂ) → Vec d →ₗ[ℂ] ℂ} {M : Vec d →ₗ[ℂ] ℂ}
    (hu : ∀ i, Varies x h (fun t ↦ u t i) (v i))
    (hL : ∀ i, Varies x h (fun t ↦ L t (basisVector i)) (M (basisVector i))) :
    Varies x h (fun t ↦ L t (u t)) (M (u x) + L x v) := by
  have hv := sum (F := fun t i ↦ u t i * L t (basisVector i))
    (A := fun i ↦ u x i * M (basisVector i) + v i * L x (basisVector i))
    (fun i ↦ (hu i).mul (hL i))
  simpa only [Finset.sum_add_distrib,linear] using hv

theorem law_apply {d : ℕ} {u v : (ι → ℂ) → Vec d} {u' v' : Vec d}
    {β : (ι → ℂ) → Law d} {β' : Law d}
    (hb : ∀ i, Varies x h (fun t ↦ lawCoordinates (β t) i) (lawCoordinates β' i))
    (hu : ∀ i, Varies x h (fun t ↦ u t i) (u' i))
    (hv : ∀ i, Varies x h (fun t ↦ v t i) (v' i))
    (k : Fin d) : Varies x h (fun t ↦ β t (u t) (v t) k)
      (β' (u x) (v x) k + β x (u x) v' k + β x u' (v x) k) := by
  let P : Vec d →ₗ[ℂ] ℂ := LinearMap.proj k
  refine apply_linear (L := fun t ↦ P.comp ((β t).flip (v t)))
    (M := P.comp (β'.flip (v x) + (β x).flip v')) hu ?_
  intro i
  exact apply_linear (L := fun t ↦ P.comp (β t (basisVector i)))
    (M := P.comp (β' (basisVector i))) hv (fun j ↦ hb (i,j,k))

theorem of_polyOn {U : (ι → ℂ) → κ → ℂ} (hg : PolyOn U g)
    (hu : ∀ j, Varies x h (fun t ↦ U t j) 0) : Varies x h g 0 := by
  obtain ⟨p,hp⟩ := hg
  suffices Varies x h (fun t ↦ MvPolynomial.eval (U t) p) 0 from
    this.congr fun t ↦ (hp t).symm
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (const (x := x) (h := h) c)
  | add p q hp hq => simpa only [map_add,add_zero] using hp.add hq
  | mul_X p j hp =>
    simpa only [map_mul,MvPolynomial.eval_X,mul_zero,zero_mul,add_zero] using hp.mul (hu j)

end Varies
end FiniteHilbert.Tangent
