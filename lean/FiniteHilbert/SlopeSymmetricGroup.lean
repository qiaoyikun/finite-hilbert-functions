import FiniteHilbert.ScalarPermutation
import FiniteHilbert.SlopeGalois
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The exact Galois group of the least field of split slopes. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

theorem ordinary_of_six (h : t.val.getD 0 ∈ k) (hd : degree k t = 6) :
    ¬(t.val = some 0 ∨ t.val = none) := by
  intro he
  have hc := degree_dvd h
  rw [hd,(fiber_count t).2,if_pos he] at hc
  exact (by decide : ¬6 ∣ 2) hc

theorem six_permutations (h : t.val.getD 0 ∈ k) (hd : degree k t = 6) :
    Nonempty (SlopeAut k t ≃* Equiv.Perm (Fin 3)) := by
  have he := ordinary_of_six h hd
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp (fun hn ↦ he (.inr hn))
  have hn : r ≠ 0 := fun e ↦ he (.inl (by rw [hr,e]))
  have hc : (squared t).ncard = 3 := by rw [squared_count,if_neg he]
  letI := (squared_finite t).to_subtype
  letI := slope_finite h
  have hb := (squared_stable h).full (squared_finite t) (squared_subset k t)
    (adjoin_squares hr hn k) (by rw [show Nat.card _ = degree k t from slope_card h,hd,hc]; decide)
  let e := MulEquiv.ofBijective _ hb
  let f : squared t ≃ Fin 3 := Finite.equivFinOfCardEq (by rw [Set.Nat.card_coe_set_eq,hc])
  exact ⟨e.trans (Equiv.Perm.permCongrHom f)⟩

theorem smaller_cyclic (h : t.val.getD 0 ∈ k) (hd : degree k t ≠ 6) :
    IsCyclic (SlopeAut k t) := by
  have hv := degree_six h
  have hh : degree k t = 1 ∨ Nat.Prime (degree k t) := by
    have hl := Nat.le_of_dvd (by decide : 0 < 6) hv
    generalize degree k t = m at *
    interval_cases m <;> norm_num at * <;> decide
  rcases hh with h₁|hp
  · letI := (Nat.card_eq_one_iff_unique.mp ((slope_card h).trans h₁)).1
    exact isCyclic_of_subsingleton
  letI : Fact (degree k t).Prime := ⟨hp⟩
  exact isCyclic_of_prime_card (slope_card h)

end FiniteHilbert.Segre.Four.Chart
