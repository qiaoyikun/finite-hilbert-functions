import FiniteHilbert.SingularIndexFormula

/-! A bounded list of ordered linear tests determines the singular indices. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
variable {n m k r j : ℕ} {A : Projection n 2} {B : Projection m 2} {H : Projection r 2}
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {F : PairMap U} {G : PairMap V} {D : PairMap W} {l : Dual ℂ (Vec 2)}
variable {L M : List ℕ} {s : ℕ} {R : Projection s 2}

theorem block_bound (h : Compression.Decomposition A L H) {k : ℕ} (hk : k ∈ L) :
    2*k+1 ≤ n := by
  induction h with
  | done _ => simp at hk
  | step hb _ ih =>
    have := hb.dim
    rcases List.mem_cons.mp hk with he | hm
    · omega
    have := ih hm
    omega

theorem zero_defect (h : Compression.Decomposition A L H) :
    defect (tensor A) 0 = 0 := by
  rw [total_defect h]
  clear h
  induction L with
  | nil => rfl
  | cons i L ih => rw [excess_cons,ih,Nat.zero_sub,add_zero]

theorem tests_iff {Z : Projection n 2} (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition Z M R) :
    (∀ j, 1 ≤ j → j ≤ (n+1)/2 → defect (tensor A) j = defect (tensor Z) j) ↔ L.Perm M := by
  constructor
  · intro he
    have eq (j) (hj : j ≤ (n+1)/2) : defect (tensor A) j = defect (tensor Z) j := by
      cases j with
      | zero => rw [zero_defect h,zero_defect g]
      | succ j => exact he _ (by omega) hj
    apply List.perm_iff_count.mpr
    intro k
    by_cases hk : 2*k+1 ≤ n
    · rw [multiplicity h,multiplicity g,eq _ (by omega),eq _ (by omega),eq _ (by omega)]
    rw [List.count_eq_zero.mpr (fun hu ↦ hk (block_bound h hu)),
      List.count_eq_zero.mpr (fun hu ↦ hk (block_bound g hu))]
  intro hp j _ _
  rw [total_defect h,total_defect g]
  exact (hp.map (fun k ↦ j-k)).sum_eq

theorem indices_eq (h : Compression.Decomposition A L H)
    (g : Compression.Decomposition B M R) (he : Congruent (tensor A) (tensor B)) :
    L.Perm M := by
  apply List.perm_iff_count.mpr
  intro k
  simp only [multiplicity h,multiplicity g,he.defect_eq]

end FiniteHilbert.Segre.Kronecker
