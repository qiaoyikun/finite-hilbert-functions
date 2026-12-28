import FiniteHilbert.QuadraticBudget
import FiniteHilbert.ImageRecord
import FiniteHilbert.SymmetricStep
import FiniteHilbert.OppositeStep

/-!
# Simultaneous estimate for the linear operator and balanced forms

On a stable subspace of dimension n, record the operator using k scalars
relative to the subspace. If u is the dimension of its balanced forms,
then 2(k + 2u) plus the sign-dependent correction is at most 2(n²+n).
-/
noncomputable section
open HilbertModality Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A P : Module.End ℂ V} {s e : Bool}
variable {a : ℂ} {U W X : Submodule ℂ V}
variable {ι : Type} [FiniteDimensional ℂ V] (C : Transport V ι)

def Charged (h : Stable A U) (s : Bool) : Prop :=
  ∃ Z : Set ℂ, Z.Finite ∧ C.records A U Z ∧
    Budget s (finrank ℂ U) (nullity (part h)) Z.ncard (size (part h) s)

theorem charged_zero (h : Stable A U) (hn : finrank ℂ U = 0) (s : Bool) :
    Charged C h s := by
  letI : Subsingleton U := finrank_zero_iff.mp hn
  have hs : size (part h) s = 0 := by
    letI : Subsingleton (solutions (part h) s) := by
      refine ⟨fun f g ↦ Subtype.ext (LinearMap.ext fun x ↦ ?_)⟩
      rw [Subsingleton.elim x 0,map_zero,map_zero]
    exact finrank_zero_of_subsingleton (R := ℂ) (M := ↥(solutions (part h) s))
  have hz : nullity (part h) = 0 := finrank_zero_of_subsingleton
  refine ⟨∅,Set.finite_empty,?_,?_⟩
  · intro σ hσ _ x hx
    have hx' : x = 0 := congrArg Subtype.val (Subsingleton.elim (⟨x,hx⟩ : U) 0)
    have he : C.act σ (0 : V) = 0 := by simpa using C.sub σ (0 : V) 0
    rw [hx',map_zero,he,map_zero]
  simp [Budget,weight,hs,hz,hn]

variable [Fintype ι]

theorem charged_self (h : Stable A U) (hi : Charged C h.image (!s)) :
    Charged C h s := by
  obtain ⟨Z,hf,hz,hb⟩ := hi
  obtain ⟨Y,hy,hr,hc⟩ := lift_zero C h hf hz
  exact ⟨Y,hy,hr,self_add s (restricted_rank h) (nullity_decreases h) hc
    (h.self.self_bound s) hb⟩

theorem charged_pair (h : Stable A U) (hz : nullity (part h) = 0)
    (ha : a ≠ 0) (hh : 0 < nullity (factor (part h) a))
    (hi : Charged C ((h.shifted a).shifted (-a)) s) :
    Charged C h s := by
  obtain ⟨Z,hf,hr,hb⟩ := hi
  obtain ⟨Y,hy,hr',hc⟩ := lift_two C h ha hf hr
  have hz' : nullity (part ((h.shifted a).shifted (-a))) = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [← hz,restricted_nullity,restricted_nullity]
    exact Submodule.finrank_mono
      (inf_le_inf_right _ (((h.shifted a).shift (-a)).trans (h.shift a)))
  rw [hz'] at hb
  refine ⟨Y,hy,hr',?_⟩
  rw [hz]
  exact paired_add s (shifted_rank h a) (paired_rank h ha) hh hc
    ((h.double a).pair_bound ha s) hb

omit [Fintype ι] in
theorem nonzero_shift (h : Stable A U) (hn : 0 < finrank ℂ U)
    (hz : nullity (part h) = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ 0 < nullity (factor (part h) a) := by
  letI : Nontrivial U := finrank_pos_iff.mp hn
  obtain ⟨a,ha⟩ := (part h).exists_eigenvalue
  have hp : 0 < nullity (factor (part h) a) := by
    apply Nat.pos_of_ne_zero
    intro he
    apply Module.End.hasEigenvalue_iff.mp ha
    rw [Module.End.eigenspace_def]
    exact Submodule.finrank_eq_zero.mp he
  refine ⟨a,?_,hp⟩
  rintro rfl
  simp only [factor,zero_smul,sub_zero,hz,lt_self_iff_false] at hp

theorem charge (h : Stable A U) (s : Bool) : Charged C h s := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U s with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|hn'
    · exact charged_zero C h hn s
    rcases Nat.eq_zero_or_pos (nullity (part h)) with hz|hz
    · obtain ⟨a,ha,hh⟩ := nonzero_shift h (by omega) hz
      apply charged_pair C h hz ha hh
      have h₁ := shifted_rank h a
      have h₂ := paired_rank h ha
      exact ih _ (by exact lt_of_le_of_lt (Nat.le.intro h₂) (show
        finrank ℂ (U.map (factor A a)) < n by omega)) _ _ rfl
    apply charged_self C h
    have he := restricted_rank h
    exact ih _ (show finrank ℂ (U.map A) < n by omega) _ _ rfl

end FiniteHilbert.Terminal.Quadrics
