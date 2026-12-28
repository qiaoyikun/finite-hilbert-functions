import FiniteHilbert.SegreInduction

/-! A second difference recovers every block multiplicity. -/
noncomputable section
open Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} {L M : Blocks K} {s t : K}

theorem difference (L : Blocks K) (t : K) (j : ℕ) :
    profile L t j + profile L t (j+2) + L.count (t,j+1) = 2*profile L t (j+1) := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,m⟩ := x
    simp only [profile_cons,List.count_cons,beq_iff_eq,Prod.mk.injEq]
    by_cases he : a = t
    · simp only [he,eq_self_iff_true,if_true,true_and]
      split <;> omega
    simp only [he,false_and,if_false]
    omega

theorem count_zero (hv : valid L) (t : K) : L.count (t,0) = 0 := by
  exact List.count_eq_zero.mpr (fun h ↦ (lt_irrefl 0) (hv _ h))

theorem profile_iff (h : valid L) (k : valid M) :
    L.Perm M ↔ ∀ t j, profile L t j = profile M t j := by
  constructor
  · intro he t j
    exact (he.map _).sum_eq
  intro he
  apply List.perm_iff_count.mpr
  rintro ⟨t,j⟩
  cases j with
  | zero => rw [count_zero h,count_zero k]
  | succ j =>
    have h₁ := difference L t j
    have h₂ := difference M t j
    rw [he,he,he] at h₁
    omega

variable [Field K] {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
variable {T : End K U} {S : End K V}

theorem Records.unique (h : Records T L) (k : Records T M) : L.Perm M :=
  (profile_iff h.pos k.pos).mpr fun t j ↦ (h.eqn t j).trans (k.eqn t j).symm

theorem Records.perm (h : Records T L) (he : L.Perm M) : Records T M := by
  refine ⟨fun x hx ↦ h.pos x (he.mem_iff.mpr hx),?_,fun t j ↦ ?_⟩
  · exact (he.symm.map _).sum_eq.trans h.dim
  exact (he.symm.map _).sum_eq.trans (h.eqn t j)

variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.balance (h : Records T L) (s : K) (j : ℕ) :
    ranks T s j + profile L s j = size L := by
  rw [h.dim,h.eqn]
  exact (shift T s ^ j).finrank_range_add_finrank_ker

theorem Records.similar_iff [IsAlgClosed K] (h : Records T L) (k : Records S M) :
    Similar T S ↔ L.Perm M := by
  constructor
  · intro he
    obtain ⟨e,_⟩ := (show Similar T S from he)
    apply (profile_iff h.pos k.pos).mpr
    intro t j
    have h₁ := h.balance t j
    rw [he.ranks_eq,h.dim,e.finrank_eq,← k.dim,← k.balance t j] at h₁
    exact Nat.add_left_cancel h₁
  intro p
  have h' := h.perm p
  refine SameRanks.similar ⟨h'.dim.symm.trans k.dim,fun t j _ _ ↦ ?_⟩
  exact Nat.add_right_cancel ((h'.balance t j).trans (k.balance t j).symm)

end FiniteHilbert.Segre
