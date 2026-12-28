import FiniteHilbert.OrderedHeads
import FiniteHilbert.ProjectivePolynomial

/-! One product per ordered projective class. Its degree bound is the
number of heads times the number of lists in the class. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Ordered
open scoped Classical

variable {d : ℕ} {u v w : Vec d} {i j : Fin d} {σ : ℂ ≃+* ℂ}
variable {s t : Index d → ℂ}
variable {k L : Subfield ℂ} {hd : 2 ≤ d}
open Parameters
variable {B : Finset (Vec (d+1))} {q r : ℕ}
open Polynomial

def pairs (x : Places q r → ℂ) : ℂ :=
  ∏ i, (x (.inr (.inl i)) - x (.inr (.inr i)))

def term (x : Places q r → ℂ) (z : Option ℂ) : ℂ :=
  pairs x * ∏ i, difference z (x (.inl i))

def termPoly (x : Places q r → ℂ) : ℂ[X] :=
  C (pairs x) * ∏ i, (Polynomial.X - C (x (.inl i)))

theorem term_reads (x : Places q r → ℂ) : ReadsAt q (term x) (termPoly x) := by
  have h := ReadsAt.prod (n := 1) (a := fun i z ↦ difference z (x (.inl i)))
    (b := fun i ↦ Polynomial.X - C (x (.inl i))) Finset.univ fun i _ ↦ ReadsAt.single _
  rw [Finset.card_univ,Fintype.card_fin,mul_one] at h
  exact h.scale _

theorem pairs_ne {x : Places q r → ℂ} (h : Function.Injective x) : pairs x ≠ 0 := by
  unfold pairs
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ sub_ne_zero.mpr (h.ne (by simp))

theorem term_zero {x : Places q r → ℂ} (h : Function.Injective x) {z : Option ℂ} :
    term x z = 0 ↔ ∃ i, z = some (x (.inl i)) := by
  cases z <;> simp [term,pairs_ne h,Finset.prod_eq_zero_iff,difference,sub_eq_zero]

variable (h : Family L u B) (e : Layout B q r)

def product (t : Index d → ℂ) (z : Option ℂ) :=
  ∏ v ∈ lists u t, term (v ∘ h.representative ∘ e) z

def productPoly (t : Index d → ℂ) :=
  ∏ v ∈ lists u t, termPoly (v ∘ h.representative ∘ e)

theorem product_reads (hv : v ∈ lists u t) :
    ReadsAt (size u*q) (product h e t) (productPoly h e t) := by
  rw [← lists_card hv]
  exact ReadsAt.prod (a := fun v ↦ term (v ∘ h.representative ∘ e))
    (lists u t) fun v _ ↦ term_reads _

theorem product_zero {z : Option ℂ} :
    product h e (invariant u) z = 0 ↔
      ∃ v ∈ lists u (invariant u), ∃ i, z = some (v (h.representative (e (.inl i)))) := by
  rw [product,Finset.prod_eq_zero_iff]
  exact exists_congr fun _ ↦ and_congr_right fun hv ↦ term_zero
    (h.inj e (mem_conjugates _ _) hv)

theorem products_apart {e f : Layout B q r} (ha : Apart e f) (z : Option ℂ) :
    product h e (invariant u) z ≠ 0 ∨ product h f (invariant u) z ≠ 0 := by
  by_contra! hn
  obtain ⟨v,hv,i,he⟩ := (product_zero h e).mp hn.1
  obtain ⟨w,hw,j,hf⟩ := (product_zero h f).mp hn.2
  exact different_heads h ha hv hw i j (Option.some.inj (he.symm.trans hf))

end FiniteHilbert.BinaryForms.Ordered
