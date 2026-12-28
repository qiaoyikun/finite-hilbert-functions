import FiniteHilbert.QuadraticRuns
import FiniteHilbert.Multiplicity

/-! Sparse counting by quadratic weight, dimension and leading run. -/

open Finset
namespace FiniteHilbert.Monomial.Quadratic
open Multiplicity

structure State where
  size : ℕ
  dim : ℕ
  zeros : ℕ
  ones : ℕ
  deriving DecidableEq, Hashable, Repr

variable {n : ℕ}

def dim (v : Bits n) : ℕ := pairsAcross (runs v)

def state (v : Bits n) : State := ⟨weight v, dim v, run false v, run true v⟩

def State.next (s : State) (b : Bool) (n : ℕ) : State :=
  if b then ⟨s.size+n+1,s.dim+(n-s.ones),0,s.ones+1⟩
  else ⟨s.size,s.dim+(n-s.zeros),s.zeros+1,0⟩

theorem dim_ties (v : Bits n) : dim v + ties v = n.choose 2 := by
  rw [dim,← dimension_runs,dimension_formula]

theorem dim_push (v : Bits n) (b : Bool) :
    dim (push b v) = dim v + (n-run b v) := by
  have hd := dim_ties (push b v)
  rw [ties_push,Nat.choose_succ_succ' n 1,Nat.choose_one_right,show 1+1=2 from rfl] at hd
  have ht := dim_ties v
  have hr : run b v ≤ n := (twin_count v b) ▸ twins_le (shapes n v) b
  omega

theorem state_push (v : Bits n) (b : Bool) :
    state (push b v) = (state v).next b n := by
  cases b <;> simp [state,State.next,dim_push,add_assoc]

theorem sum_push (f : Bits (n+1) → ℕ) :
    ∑ v, f v = (∑ v : Bits n, f (push true v)) + ∑ v : Bits n, f (push false v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ Bool)).sum_comp f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

def step (b : Bool) (n r : ℕ) (s : State) : Option State :=
  let t := s.next b n
  if t.size ≤ r then some t else none

/-- Keep only partial words whose weight has not passed the target. -/
def states (r : ℕ) : ℕ → Counts State
  | 0 => Multiplicity.add ∅ ⟨0,0,0,0⟩ 1
  | n+1 =>
    let m := states r n
    collect m (step false n r) (collect m (step true n r) ∅)

theorem step_spec (b : Bool) (r : ℕ) (f : State → ℕ) (v : Bits n) :
    (if weight v ≤ r then ((step b n r (state v)).map f).getD 0 else 0) =
      if weight (push b v) ≤ r then f (state (push b v)) else 0 := by
  have he : ((state v).next b n).size = weight (push b v) := by rw [← state_push]; rfl
  unfold step
  dsimp only
  rw [he,state_push]
  by_cases h : weight (push b v) ≤ r
  · have hv : weight v ≤ r := by rw [weight_push] at h; omega
    rw [if_pos hv,if_pos h,if_pos h]
    rfl
  rw [if_neg h,if_neg h]
  simp

theorem states_spec (r n : ℕ) (f : State → ℕ) :
    mass (states r n) f = ∑ v : Bits n, if weight v ≤ r then f (state v) else 0 := by
  induction n generalizing f with
  | zero =>
    rw [states,add_mass,Multiplicity.empty,one_mul,zero_add,Fintype.sum_unique]
    simp only [weight,Nat.zero_le,ite_true]
    rfl
  | succ n ih =>
    rw [states,collect_mass,collect_mass,Multiplicity.empty,zero_add,ih,ih,sum_push]
    simp only [step_spec]

end FiniteHilbert.Monomial.Quadratic
