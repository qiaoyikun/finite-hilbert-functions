import FiniteHilbert.OrderedChange
import FiniteHilbert.BracketWeights

/-! Append an auxiliary point to the ordered list. There is always a
natural number in the source chart whose image is finite and nonzero. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical
open Parameters Descent

variable {d : ℕ} {u v w : Vec d} {σ τ : ℂ ≃+* ℂ}
  {k L : Subfield ℂ} {hd : 2 ≤ d} {x y : ℂ}

def pointed (x : ℂ) (u : Vec d) : Vec (d+1) := Fin.cons x u

@[simp] theorem pointed_zero (x : ℂ) (u : Vec d) : pointed x u 0 = x := Fin.cons_zero _ _

@[simp] theorem pointed_succ (x : ℂ) (u : Vec d) (i : Fin d) :
    pointed x u i.succ = u i := Fin.cons_succ _ _ _

theorem pointed_map (σ : ℂ ≃+* ℂ) (x : ℂ) (u : Vec d) :
    σ ∘ pointed x u = pointed (σ x) (σ ∘ u) := by
  funext i
  cases i using Fin.cases <;> simp

theorem pointed_permute (h : pointed y v ∈ images (pointed x u)) (π : Equiv.Perm (Fin d)) :
    pointed y (v ∘ π) ∈ images (pointed x (u ∘ π)) := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa using hg 0
  | succ i => simpa using hg (π i).succ

theorem pointed_tail (h : pointed y v ∈ images (pointed x u)) : v ∈ images u := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun i ↦ by simpa using hg i.succ⟩

open Polynomial

theorem avoid_pair {a b c e : ℂ} (hn : e*a ≠ b*c) :
    ∃ n : ℕ, b + n*a ≠ 0 ∧ e + n*c ≠ 0 := by
  let p (v w : ℂ) := C v + X * C w
  have hz {v w : ℂ} (h : p v w = 0) : v = 0 ∧ w = 0 :=
    ⟨by simpa [p] using congrArg (eval (0 : ℂ)) h,
     by simpa [p] using congrArg (fun f : ℂ[X] ↦ f.coeff 1) h⟩
  have hp : p b a ≠ 0 := by
    intro h
    obtain ⟨rfl,rfl⟩ := hz h
    simp at hn
  have hq : p e c ≠ 0 := by
    intro h
    obtain ⟨rfl,rfl⟩ := hz h
    simp at hn
  obtain ⟨n,hn⟩ := Brackets.natural_avoid (fun _ : Unit ↦ p b a * p e c)
    (fun _ ↦ mul_ne_zero hp hq)
  exact ⟨n,by simpa only [p,eval_mul,eval_add,eval_C,eval_X,mul_eq_zero,not_or,ne_eq] using hn ()⟩

theorem pointed_chart (h : v ∈ images u) :
    ∃ (n : ℕ) (x : ℂ), x ≠ 0 ∧ pointed x v ∈ images (pointed n u) := by
  obtain ⟨a,b,c,e,hn,he⟩ := (descent (RingHom.id ℂ) u v).mp h
  obtain ⟨n,ht,hb⟩ := avoid_pair hn
  refine ⟨n,_,div_ne_zero ht hb,(descent (RingHom.id ℂ) _ _).mpr ⟨a,b,c,e,hn,?_⟩⟩
  intro i
  cases i using Fin.cases with
  | zero => exact (div_mul_cancel₀ _ hb).symm
  | succ i => simpa using he i

end FiniteHilbert.BinaryForms.Ordered
