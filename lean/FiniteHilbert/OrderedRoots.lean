import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra

/-!
# Passing a closed condition through unordered finite tuples

If the elementary symmetric coordinates of a tuple are in the closure
of those of a family, one ordering of the tuple is in the closure of
the family. No invariance of the family under permutations is required.
-/

noncomputable section
open MvPolynomial Equiv
namespace FiniteHilbert.BinaryForms

variable {k : Type*} [Field k] {d : ℕ}
local notation "Pol" => MvPolynomial (Fin d) k

def elementary (x : Fin d → k) (i : Fin d) : k :=
  eval x (esymm (Fin d) k (i.val + 1))

theorem factor_symmetric {p : Pol} (hp : p.IsSymmetric) :
    ∃ q : Pol, ∀ x, eval x p = eval (elementary x) q := by
  obtain ⟨q,hq⟩ := esymmAlgHom_surjective k (show Fintype.card (Fin d) ≤ d by simp)
    ⟨p,hp⟩
  refine ⟨q,fun x ↦ ?_⟩
  have he := congrArg Subtype.val hq
  rw [esymmAlgHom_apply] at he
  rw [← show _ = p from he]
  exact aeval_bind₁ x (fun i : Fin d ↦ esymm (Fin d) k (i.val+1)) q

def allOrders (p : Pol) : Pol := ∏ σ : Perm (Fin d), rename σ p

theorem symmetric_product (p : Pol) : (allOrders p).IsSymmetric := by
  intro e
  rw [allOrders,map_prod]
  simp_rw [rename_rename]
  exact Equiv.prod_comp (Equiv.mulLeft e) (fun σ : Perm (Fin d) ↦ rename σ p)


/-- A point in the Zariski closure, tested by equations over k. -/
def Limit (S : Set (Fin d → k)) (x : Fin d → k) : Prop :=
  ∀ p : Pol, (∀ y ∈ S, eval y p = 0) → eval x p = 0

theorem combine {S : Set (Fin d → k)} (x : Fin d → k)
    (h : ∀ σ : Perm (Fin d), ¬ Limit S (x ∘ σ)) :
    ∃ p : Pol, (∀ y ∈ S, eval y p = 0) ∧ ∀ σ : Perm (Fin d), eval (x ∘ σ) p = 1 := by
  classical
  unfold Limit at h
  push_neg at h
  choose p hp hn using h
  let f (σ : Perm (Fin d)) := 1 - C (eval (x ∘ σ) (p σ))⁻¹ * p σ
  refine ⟨1 - ∏ σ, f σ, fun y hy ↦ ?_, fun σ ↦ ?_⟩
  · simp [f,hp _ y hy]
  have he : eval (x ∘ σ) (f σ) = 0 := by simp [f,hn σ]
  rw [map_sub,map_one,map_prod,Finset.prod_eq_zero (Finset.mem_univ σ) he,sub_zero]

theorem order_lift {S : Set (Fin d → k)} {x : Fin d → k}
    (h : Limit (elementary '' S) (elementary x)) :
    ∃ σ : Perm (Fin d), Limit S (x ∘ σ) := by
  by_contra! he
  obtain ⟨p,hp,hn⟩ := combine x he
  obtain ⟨q,hq⟩ := factor_symmetric (symmetric_product p)
  have hz : eval (elementary x) q = 0 := by
    apply h
    rintro _ ⟨y,hy,rfl⟩
    rw [← hq,allOrders,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Perm (Fin d)))
    rw [eval_rename]
    exact hp y hy
  rw [← hq,allOrders,map_prod] at hz
  simp only [eval_rename,hn,Finset.prod_const_one,one_ne_zero] at hz

end FiniteHilbert.BinaryForms
