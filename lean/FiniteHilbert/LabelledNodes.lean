import FiniteHilbert.TransitiveNodes
import FiniteHilbert.BlockInterpolation
import FiniteHilbert.CrossTests

/-!
# Realize finitely many transitive groups of nodes in any prescribed open set

The labels will be root multiplicities. Each group has its own
irreducible polynomial. Distinct groups need no common Galois hypothesis.
-/
noncomputable section
namespace FiniteHilbert.Parameters
open Polynomial
open scoped Classical
variable {ι κ : Type} {k : Subfield ℂ} {x y : ι → ℂ} {w : ι → κ}

structure LabelledNodes (k : Subfield ℂ) (w : ι → κ) (x : ι → ℂ) : Prop where
  distinct : ∀ i j, w i = w j → x i = x j → i = j
  stable : ∀ σ, Fixes k ∅ σ → ∀ i, ∃ j, w i = w j ∧ σ (x i) = x j
  transitive : ∀ i j, w i = w j → ∃ σ, Fixes k ∅ σ ∧ σ (x i) = x j

variable [Fintype ι]

def LabelDegrees (k : Subfield ℂ) (w : ι → κ) : Prop :=
  ∀ a : κ, let n := Nat.card {i // w i = a}
    0 < n → HasDegree k n

theorem seed_nodes (h : LabelDegrees k w) : ∃ x, LabelledNodes k w x := by
  have hs (a : κ) : ∃ r : {i // w i = a} → ℂ, Nodes k r := by
    apply has_nodes
    simpa only [Nat.card_eq_fintype_card] using h a
  choose r hr using hs
  let f (i : ι) := r (w i) ⟨i,rfl⟩
  have he (a : κ) (i : {i // w i = a}) : f i.val = r a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  refine ⟨f,?_,?_,?_⟩
  · intro i j hij hx
    let b : {l // w l = w i} := ⟨j,hij.symm⟩
    exact congrArg Subtype.val ((hr (w i)).injective (show r (w i) ⟨i,rfl⟩ = r (w i) b
      from hx.trans (he _ b)))
  · intro σ hσ i
    obtain ⟨j,hj⟩ := (hr (w i)).stable σ hσ ⟨i,rfl⟩
    exact ⟨j.val,j.property.symm,hj.trans (he _ j).symm⟩
  intro i j hij
  let b : {l // w l = w i} := ⟨j,hij.symm⟩
  obtain ⟨σ,hσ,hx⟩ := (hr (w i)).transitive ⟨i,rfl⟩ b
  exact ⟨σ,hσ,hx.trans (he _ b).symm⟩

theorem LabelledNodes.map (h : LabelledNodes k w x)
    (c : κ × Fin (Fintype.card ι) → ℕ)
    (hy : Function.Injective (Projection.blockValues w x (fun a ↦ (c a : ℂ)))) :
    LabelledNodes k w (Projection.blockValues w x (fun a ↦ (c a : ℂ))) := by
  refine ⟨fun _ _ _ he ↦ hy he,?_,?_⟩
  · intro σ hσ i
    obtain ⟨j,hj,he⟩ := h.stable σ hσ i
    exact ⟨j,hj,Projection.blockValues_map _ hj he c⟩
  intro i j hij
  obtain ⟨σ,hσ,he⟩ := h.transitive i j hij
  exact ⟨σ,hσ,Projection.blockValues_map _ hij he c⟩


open MvPolynomial BinaryForms

theorem LabelDegrees.dense [Finite κ] (h : LabelDegrees k w) (hx : Function.Injective x)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) :
    ∃ y, Function.Injective y ∧ LabelledNodes k w y ∧ ReflectsCross x y ∧ MvPolynomial.eval y p ≠ 0 := by
  obtain ⟨z,hz⟩ := seed_nodes h
  obtain ⟨q,hq,hw⟩ := cross_open hx
  have hq' : q ≠ 0 := fun he ↦ hq (by rw [he,map_zero])
  obtain ⟨c,_,hc⟩ := Projection.values_avoid hz.distinct (mul_ne_zero hq' hp)
  rw [map_mul] at hc
  obtain ⟨hi,hr⟩ := hw _ (left_ne_zero_of_mul hc)
  exact ⟨_,hi,hz.map c hi,hr,right_ne_zero_of_mul hc⟩

end FiniteHilbert.Parameters
