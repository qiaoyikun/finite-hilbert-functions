import FiniteHilbert.FibreEquation
import FiniteHilbert.ConstructibleComposition
import FiniteHilbert.FiniteSetGraph

/-!
# Constructibility of the coefficients of the fibre polynomial

First encode the fibre before choosing the extra coordinate. Evaluation
of this polynomial at the chosen integer is polynomial on each member
of the finite constructible partition.
-/

noncomputable section
open HilbertModality Polynomial
namespace FiniteHilbert.Codes

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] {S : Set (κ → ℂ)}
  {R : Fibers.Relation ι κ}

theorem equation_eq_map (h : S.Finite) :
    equation h = (pack h.toFinset).map (evalRingHom (first h : ℂ)) := by
  rw [equation,pack,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro x _
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem equation_coeff (h : S.Finite) (j n : ℕ) (hb : S.ncard ≤ n) :
    (equation h).coeff j =
      ∑ i : Fin (n * (Fintype.card κ - 1) + 1),
        ((pack h.toFinset).coeff j).coeff i.val * (first h : ℂ) ^ i.val := by
  rw [equation_eq_map,coeff_map]
  have hd := inner_degree h.toFinset j
  rw [Set.ncard_eq_toFinset_card S h] at hb
  have hl := Nat.lt_succ_of_le (hd.trans (Nat.mul_le_mul_right (Fintype.card κ - 1) hb))
  exact (eval_eq_sum_range' hl (first h : ℂ)).trans
    (Fin.sum_univ_eq_sum_range (fun i ↦ ((pack h.toFinset).coeff j).coeff i *
      (first h : ℂ) ^ i) _).symm

def equationList (hf : ∀ x, (R x).Finite) (q : J → ℕ) (x : ι → ℂ) (j : J) :=
  (equation (hf x)).coeff (q j)

theorem equation_graph (hr : ConstructibleSet (Fibers.graph R)) (hf : ∀ x, (R x).Finite)
    (q : J → ℕ) : ConstructibleMap (equationList hf q) := by
  obtain ⟨n,hn⟩ := Uniform.finite_bound hr hf
  obtain ⟨B,hB⟩ := first_uniform hr hf
  let M := n * (Fintype.card κ - 1) + 1
  let ps := packed R hf (fun p : J × Fin M ↦ q p.1) (fun p ↦ p.2.val)
  have hp : ConstructibleMap ps := packed_graph hr hf _ _
  let a (x) : Fin (B+1) := ⟨first (hf x),Nat.lt_succ_of_le (hB x)⟩
  have ha (i) : ConstructibleSet {x | a x = i} := by
    convert first_def hr hf i.val using 1
    exact Set.ext fun _ ↦ Fin.ext_iff
  let ev (i : Fin (B+1)) (p : J × Fin M → ℂ) (j : J) :=
    ∑ l : Fin M, p (j,l) * (i.val : ℂ) ^ l.val
  have hv (i) : ConstructibleMap (ev i) := by
    apply ConstructibleMap.of_poly
    intro j
    exact PolyOn.sum (fun l ↦ (PolyOn.coord id (j,l)).mul (PolyOn.const id _))
  have he : equationList hf q = fun x ↦ ev (a x) (ps x) :=
    funext fun x ↦ funext fun j ↦ equation_coeff (hf x) (q j) n (hn x)
  rw [he]
  exact ConstructibleMap.by_cases a ha (fun i ↦ ev i ∘ ps) (fun i ↦ (hv i).comp hp)

end FiniteHilbert.Codes
