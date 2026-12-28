import FiniteHilbert.ShearBasis

/-!
# Increasing the total weight of the standard monomials

The span of words at or above each threshold is carried injectively
into the corresponding span after applying an elementary substitution
to the limit table. A failure of stability forces strict inclusion.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

/-- The complementary monomial ideal is strongly stable with X₀ first. -/
def Shifted {n : ℕ} (D : Finset (Word n)) : Prop :=
  ∀ ⦃i j : Fin n⦄, i < j → ∀ w : Word n, {i}+w ∈ D → {j}+w ∈ D

namespace Alphabet

variable {n d e : ℕ} {β : Law d} (A : Alphabet n e β)

def above (t : ℕ) : Submodule ℂ (Vec d) :=
  Submodule.span ℂ (A.read '' {w | t ≤ weight e w})

theorem above_mem (w : Word n) (t : ℕ) (h : t ≤ weight e w) : A.read w ∈ A.above t :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem above_support {t : ℕ} {x : Vec d} (hx : x ∈ A.above t)
    {k : Fin d} (hk : A.frame x k ≠ 0) : t ≤ A.wtAt k := by
  by_contra hn
  let p : Vec d →ₗ[ℂ] ℂ := (LinearMap.proj k).comp A.frame.toLinearMap
  have hs : A.above t ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,(hw : t ≤ weight e w),rfl⟩
    exact show A.frame (A.read w) k = 0 from by_contra fun hh ↦
      hn (hw.trans (A.weight_le hh))
  exact hk (hs hx)

def total : ℕ := ∑ t ∈ Finset.range ((e+2)^n * (e+1)), finrank ℂ (A.above t)

theorem total_bound : A.total ≤ (e+2)^n * (e+1) * d := by
  refine (Finset.sum_le_sum (s := Finset.range ((e+2)^n * (e+1)))
    (f := fun t ↦ finrank ℂ (A.above t)) (g := fun _ ↦ d) ?_).trans_eq ?_
  · intro t _
    simpa [Vec] using (A.above t).finrank_le
  simp

variable {i j : Fin n} {R : LocalModel}
    (hm : ModelsLaw R A.limit) (h : i < j)

def substitution (h : i < j) := A.frame.trans (A.table.triEquiv h)

theorem map_above (t : ℕ) :
    (A.above t).map (A.substitution h).toLinearMap ≤ (A.table.changed hm h).above t := by
  rintro _ ⟨x,hx,rfl⟩
  change A.table.triangular i j (A.frame x) ∈ _
  rw [← (Pi.basisFun ℂ (Fin d)).sum_repr (A.frame x),map_sum]
  apply Submodule.sum_mem
  intro k _
  rw [map_smul,Pi.basisFun_repr,show (Pi.basisFun ℂ (Fin d)) k = basisVector k from
    Pi.basisFun_apply _ _ _,A.table.tri_apply]
  by_cases hk : A.frame x k = 0
  · rw [hk,zero_smul]; exact zero_mem _
  exact Submodule.smul_mem _ _ ((A.table.changed hm h).above_mem (A.word k) t
    (A.above_support hx hk))

theorem map_above_strict {w : Word n} (hw : {i}+w ∈ A.table.diagram)
    (hn : {j}+w ∉ A.table.diagram) :
    (A.above (weight e ({j}+w))).map (A.substitution h).toLinearMap <
      (A.table.changed hm h).above (weight e ({j}+w)) := by
  refine lt_of_le_not_ge (A.map_above hm h _) ?_
  intro hle
  obtain ⟨x,hx,he⟩ := hle ((A.table.changed hm h).above_mem ({j}+w) _ le_rfl)
  change A.table.triangular i j (A.frame x) = A.table.column i j ({j}+w) at he
  have hz : A.frame x ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact A.table.gained h hw he.symm
  obtain ⟨k,hk,hk'⟩ := A.table.tri_highest h hz
  apply hk
  rw [← hk',he,A.table.top h (A.above_support hx hk)]
  apply if_neg
  intro ht
  exact hn (ht.symm ▸ A.table.label_mem k)

theorem total_lt {w : Word n} (hw : {i}+w ∈ A.table.diagram)
    (hn : {j}+w ∉ A.table.diagram) :
    A.total < (A.table.changed hm h).total := by
  refine Finset.sum_lt_sum (fun t _ ↦ ?_) ⟨weight e ({j}+w),?_,?_⟩
  · exact ((A.substitution h).finrank_map_eq (A.above t)).ge.trans
      (Submodule.finrank_mono (A.map_above hm h _))
  · apply Finset.mem_range.mpr
    apply weight_bound
    rcases (A.table.mem_diagram _).mp hw with he|⟨k,hk⟩
    · exact (Multiset.singleton_ne_zero i (add_eq_zero.mp he).1).elim
    have hb := A.table.bound k
    simpa only [hk,Multiset.card_add,Multiset.card_singleton] using hb
  exact lt_of_eq_of_lt ((A.substitution h).finrank_map_eq _).symm
    (Submodule.finrank_lt_finrank_of_lt (A.map_above_strict hm h hw hn))

end Alphabet
end FiniteHilbert.Monomial
