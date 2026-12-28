import FiniteHilbert.GenericLine

/-!
# A uniform bound for exceptional partners

Specialize a bivariate polynomial to the line with one coordinate
fixed. The degrees of all the specializations are bounded together.
-/

noncomputable section
open MvPolynomial
namespace FiniteHilbert.Parameters.Plane

variable {k : Subfield ℂ} {α : Type*}

def pair (x y : α) : Bool → α
  | false => x
  | true => y

theorem pair_eta (z : Bool → α) : pair (z false) (z true) = z := by
  funext i
  cases i <;> rfl

def value (g : MvPolynomial Bool k) (x y : ℂ) := aeval (pair x y) g

def slice (g : MvPolynomial Bool k) (x : ℂ) : Polynomial ℂ :=
  aeval (pair (Polynomial.C x) Polynomial.X) g

theorem eval_slice (g : MvPolynomial Bool k) (x y : ℂ) :
    (slice g x).eval y = value g x y := by
  unfold slice value
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,aeval_C,Polynomial.algebraMap_apply,Polynomial.eval_C]
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,Polynomial.eval_mul,hp,aeval_X,aeval_X]
    cases i <;> simp [pair]

theorem degree_bound (g : MvPolynomial Bool k) :
    ∃ d, ∀ x, (slice g x).natDegree ≤ d := by
  unfold slice
  induction g using MvPolynomial.induction_on with
  | C c => exact ⟨0,fun x ↦ by simp [Polynomial.algebraMap_apply]⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e,fun x ↦ ?_⟩
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hd x) (he x))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun x ↦ ?_⟩
    rw [map_mul,aeval_X]
    apply (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hd x) ?_)
    cases i <;> simp [pair]


def partners (g : MvPolynomial Bool k) (x : ℂ) := {y | value g x y = 0}

def exceptional (g : MvPolynomial Bool k) := {x | ∀ y, value g x y = 0}

theorem partners_eq {g : MvPolynomial Bool k} {x : ℂ} (h : x ∉ exceptional g) :
    partners g x = (↑(slice g x).roots.toFinset : Set ℂ) := by
  have hn : slice g x ≠ 0 := fun hs ↦ h (fun y ↦ by rw [← eval_slice,hs,Polynomial.eval_zero])
  ext y
  simp only [partners,Set.mem_setOf_eq,Finset.mem_coe,Multiset.mem_toFinset,
    Polynomial.mem_roots hn,Polynomial.IsRoot,eval_slice]

theorem partners_finite {g : MvPolynomial Bool k} {x : ℂ} (h : x ∉ exceptional g) :
    (partners g x).Finite := by
  rw [partners_eq h]
  exact Finset.finite_toSet _

theorem bounded (g : MvPolynomial Bool k) :
    ∃ d : ℕ, ∀ x ∉ exceptional g, (partners g x).ncard ≤ d := by
  obtain ⟨d,hd⟩ := degree_bound g
  refine ⟨d,fun x hx ↦ ?_⟩
  rw [partners_eq hx,Set.ncard_coe_Finset]
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hd x))

end FiniteHilbert.Parameters.Plane
