import FiniteHilbert.HomogeneousColumns
import HilbertModality.Constructible

/-!
# Simultaneous evaluation on a family of points and at a candidate limit

The only possible obstruction to projecting the paired evaluation
algebra injectively onto the first factor is a polynomial vanishing
on the family but not at the proposed limit.
-/

noncomputable section
open Submodule MvPolynomial
namespace FiniteHilbert.Uniform

theorem mem_adjoin_powers {A : Type} [CommRing A] [Algebra ℂ A] {s : Set A}
    (h : 1 ∈ s) {x : A} :
    x ∈ Algebra.adjoin ℂ s ↔ ∃ n : ℕ, x ∈ span ℂ s ^ n := by
  have he : 1 ≤ span ℂ s := Submodule.one_le.mpr (subset_span h)
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact ⟨1,by rw [pow_one]; exact subset_span hx⟩
    | algebraMap x => exact ⟨0,by rw [pow_zero]; exact mem_one.mpr ⟨x,rfl⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n + m,add_mem (pow_le_pow_right' he (Nat.le_add_right n m) hn)
        (pow_le_pow_right' he (Nat.le_add_left m n) hm)⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      exact ⟨n + m,by rw [pow_add]; exact mul_mem_mul hn hm⟩
  rintro ⟨n,hn⟩
  suffices span ℂ s ^ n ≤ (Algebra.adjoin ℂ s).toSubmodule from this hn
  clear hn x
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.mpr (Algebra.adjoin ℂ s).one_mem
  | succ n ih =>
    have hs : span ℂ s ≤ (Algebra.adjoin ℂ s).toSubmodule := span_le.mpr Algebra.subset_adjoin
    rw [pow_succ]
    exact mul_le.mpr fun _ ha _ hb ↦ (Algebra.adjoin ℂ s).mul_mem (ih ha) (hs hb)

variable {T J : Type} (u : T → J → ℂ) (y : J → ℂ)

def pair (j : J) : (T → ℂ) × ℂ := (fun t ↦ u t j,y j)

def padded (j : Option J) : (T → ℂ) × ℂ := j.elim 1 (pair u y)

theorem pair_eval (p : MvPolynomial J ℂ) :
    (aeval (pair u y)) p = ((fun t ↦ eval (u t) p),eval y p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C,eval_C]; rfl
  | add p q hp hq => rw [map_add,hp,hq]; simp only [map_add]; rfl
  | mul_X p j hp => rw [map_mul,aeval_X,hp]; simp only [map_mul,eval_X]; rfl

theorem padded_adjoin :
    Algebra.adjoin ℂ (Set.range (padded u y)) = (aeval (R := ℂ) (pair u y)).range := by
  rw [← Algebra.adjoin_range_eq_range_aeval]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
  · rintro _ ⟨_|j,rfl⟩
    · exact one_mem _
    exact Algebra.subset_adjoin (Set.mem_range_self j)
  rintro _ ⟨j,rfl⟩
  exact ⟨some j,rfl⟩

theorem closure_iff_disjoint :
    y ∈ zeroLocus (vanishingIdeal (Set.range u)) ↔ ∀ n : ℕ,
      Disjoint (span ℂ (Set.range (padded u y)) ^ n)
        (LinearMap.ker (LinearMap.fst ℂ (T → ℂ) ℂ)) := by
  have hone : 1 ∈ Set.range (padded u y) := ⟨none,rfl⟩
  rw [mem_zeroLocus_iff]
  simp only [mem_vanishingIdeal_iff,Set.forall_mem_range,Submodule.disjoint_def,
    LinearMap.mem_ker,LinearMap.fst_apply]
  constructor
  · intro h n z hz he
    have hm := (mem_adjoin_powers hone).mpr ⟨n,hz⟩
    rw [padded_adjoin,AlgHom.mem_range] at hm
    obtain ⟨p,rfl⟩ := hm
    rw [pair_eval] at he ⊢
    exact Prod.ext he (h p (fun t ↦ congrFun he t))
  intro h p hp
  have hm : (aeval (pair u y)) p ∈ Algebra.adjoin ℂ (Set.range (padded u y)) := by
    rw [padded_adjoin]
    exact ⟨p,rfl⟩
  rw [pair_eval,mem_adjoin_powers hone] at hm
  obtain ⟨n,hn⟩ := hm
  exact congrArg Prod.snd (h n _ hn (funext hp))

end FiniteHilbert.Uniform
