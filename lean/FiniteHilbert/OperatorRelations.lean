import FiniteHilbert.OperatorEvaluation

/-! Relations for the quotient of vector polynomials with a nilpotence cutoff. -/
noncomputable section
open Polynomial Module LinearMap
namespace FiniteHilbert.PencilIndex

variable {K : Type*} [Field K] {n : ℕ}

def relation (T : Op K n) (x : Fin n → K) : Col K n :=
  (X : K[X]) • liftVec x - liftVec (T x)

def generators (T : Op K n) (j : ℕ) : Set (Col K n) :=
  Set.range (relation T) ∪ Set.range fun u : Col K n ↦ (X : K[X])^j • u

def lattice (T : Op K n) (j : ℕ) := Submodule.span K[X] (generators T j)

theorem contains_power (T : Op K n) (j : ℕ) (u : Col K n) :
    (X : K[X])^j • u ∈ lattice T j :=
  Submodule.subset_span (Or.inr ⟨u,rfl⟩)

theorem reduces (T : Op K n) (j a : ℕ) (x : Fin n → K) :
    (X : K[X])^a • liftVec x - liftVec ((T^a) x) ∈ lattice T j := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h : relation T ((T^a) x) ∈ lattice T j :=
      Submodule.subset_span (Or.inl ⟨_,rfl⟩)
    rw [pow_succ',mul_smul,pow_succ',Module.End.mul_apply]
    unfold relation at h
    simpa [smul_sub] using (lattice T j).add_mem
      ((lattice T j).smul_mem (X : K[X]) ih) h

theorem eval_lattice (T : Op K n) (j : ℕ) {u : Col K n} (hu : u ∈ lattice T j) :
    evaluate T u ∈ range (T^j) := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    rcases h with ⟨x,rfl⟩ | ⟨v,rfl⟩
    · simp [relation,eval_mul,eval_const]
    · exact ⟨evaluate T v,by rw [eval_mul,map_pow,aeval_X]⟩
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul p u _ hu =>
    obtain ⟨x,hx⟩ := hu
    refine ⟨aeval T p x,?_⟩
    rw [eval_mul,← hx,← Module.End.mul_apply,← Module.End.mul_apply]
    simpa only [aeval_X] using DFunLike.congr_fun (((commute_X p).map (aeval T)).pow_left j) x

end FiniteHilbert.PencilIndex
