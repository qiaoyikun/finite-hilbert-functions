import FiniteHilbert.SegreMove

/-! From projective similarity to a permutation of the blocks, and back. -/
noncomputable section
open FiniteHilbert.RegularPencil Module LinearMap FiniteHilbert.Operator
namespace FiniteHilbert.Segre

open scoped Classical

variable {K : Type*} [Field K] {U : Type*} [AddCommGroup U] [Module K U]
variable {T : End K U} {L : Blocks K} {s t : K}
variable {M : Blocks K} {a b c d : K}
variable {V : Type*} [AddCommGroup V] [Module K V] {S : End K V}
variable [FiniteDimensional K U] [FiniteDimensional K V]

theorem Records.avoids_iff (h : Records T L) (hn : a ≠ 0 ∨ b ≠ 0) :
    Avoids L a b ↔ finrank K (range (line T a b)) = finrank K U := by
  rw [Segre.avoids_iff h.pos]
  have he := h.power hn 1
  rw [powerRank,pow_one,h.dim] at he
  omega

theorem Records.moved_balance (h : Records T L) (hd : a*d-b*c ≠ 0)
    (ha : Avoids L a b) (t : K) (j : ℕ) :
    powerRank T (c-t*a) (d-t*b) j + profile (moved L a b c d) t j = size L := by
  rw [moved_profile ha]
  exact h.power (finite_row hd t) j

theorem Records.permutation (h : Records T L) (k : Records S M) {u : U ≃ₗ[K] V}
    (f : Fraction T S u a b c d) :
    Avoids L a b ∧ (moved L a b c d).Perm M := by
  have ha := (h.avoids_iff (nonpole f.det)).mpr (finrank_range_of_inj f.injective)
  refine ⟨ha,(profile_iff (moved_valid h.pos) k.pos).mpr fun t j ↦ ?_⟩
  have he : powerRank T (c-t*a) (d-t*b) j = ranks S t j := by
    simpa only [power_shift,one_mul,neg_mul,neg_add_eq_sub] using f.power_rank (-t) 1 j
  have hb := h.moved_balance f.det ha t j
  rw [he,h.dim,u.finrank_eq,← k.dim,← k.balance t j] at hb
  exact Nat.add_left_cancel hb

theorem Records.projective_iff [IsAlgClosed K] (h : Records T L) (k : Records S M) :
    ProjectiveSimilarity T S ↔ Match L M := by
  constructor
  · rintro ⟨u,a,b,c,d,f⟩
    exact ⟨a,b,c,d,f.det,h.permutation k f⟩
  intro hm
  have hd := hm.size_eq
  refine (RegularPencil.projective_iff (h.dim.symm.trans (hd.trans k.dim))).mpr ?_
  obtain ⟨a,b,c,d,hn,ha,hp⟩ := hm
  refine ⟨a,b,c,d,hn,(h.avoids_iff (nonpole hn)).mp ha,fun t j _ _ ↦ ?_⟩
  have he := h.moved_balance hn ha t j
  rw [(profile_iff (moved_valid h.pos) k.pos).mp hp,hd,← k.balance t j] at he
  exact Nat.add_right_cancel he

end FiniteHilbert.Segre
