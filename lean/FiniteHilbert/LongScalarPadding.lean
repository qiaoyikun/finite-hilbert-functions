import FiniteHilbert.LongScalarSamples
import FiniteHilbert.RootKernels

/-! Lifting a limit of normalized polynomials of possibly different degrees. -/
noncomputable section
open HilbertModality Module FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar

variable {n r l d e : ℕ} {u : Vec r} {v : Vec l}

open MvPolynomial

def pad (h : r ≤ n) (u : Vec r) : Vec n :=
  Function.extend (Fin.castLEEmb h) u 0

theorem project_pad (h : r ≤ n) (u : Vec r) :
    pad h u ∘ (Fin.castLEEmb h) = u :=
  funext fun i ↦ (Fin.castLEEmb h).injective.extend_apply _ _ i

theorem pad_out (h : r ≤ n) (u : Vec r) (i : Fin n)
    (hi : i ∉ Set.range (Fin.castLEEmb h)) : pad h u i = 0 :=
  Function.extend_apply' _ _ _ hi

theorem samples_pad (h : r ≤ n) (u : Vec r) : samples (pad h u) = samples u := by
  ext z
  unfold samples
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb h))) ?_,
    Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show pad h u ((Fin.castLEEmb h) i) = u i from congrFun (project_pad h u) i]
  intro i _ hi
  rw [pad_out h u i (by rintro ⟨j,rfl⟩; exact hi (Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩)),
    zero_mul,add_zero]

def SampleLimit (S : Set (Vec r)) (f : ℂ → ℂ) : Prop :=
  ∀ p : MvPolynomial ℂ ℂ, (∀ u ∈ S, eval (samples u) p = 0) → eval f p = 0

theorem elementary_limit {S : Set (Vec r)} (hr : r ≤ n) (hl : l ≤ n)
    (h : SampleLimit S (samples v)) :
    Limit (elementary '' (pad hr '' S)) (elementary (pad hl v)) := by
  intro p hp
  obtain ⟨q,hq⟩ := PolyOn.eval (y := @elementary ℂ _ n) sample_elementary p
  dsimp only at hq
  rw [hq,samples_pad]
  apply h q
  intro u hu
  rw [← samples_pad hr u,← hq]
  exact hp _ ⟨_,⟨u,hu,rfl⟩,rfl⟩

theorem project_limit {S : Set (Vec r)} {v : Vec n} (hr : r ≤ n)
    (h : Limit (pad hr '' S) v) : ∃ w, Limit S w ∧ samples w = samples v := by
  let w := v ∘ (Fin.castLEEmb hr)
  refine ⟨w,?_,?_⟩
  · intro p hp
    apply h.test (PolyOn.eval (y := fun x ↦ x ∘ (Fin.castLEEmb hr))
      (fun i ↦ PolyOn.coord id _) p)
    rintro _ ⟨u,hu,rfl⟩
    rw [project_pad]
    exact hp _ hu
  have hw : pad hr w = v := by
    ext i
    by_cases hi : i ∈ Set.range (Fin.castLEEmb hr)
    · obtain ⟨j,rfl⟩ := hi
      exact congrFun (project_pad hr w) j
    rw [pad_out hr w i hi]
    exact (h.test (PolyOn.coord id i) (by rintro _ ⟨u,_,rfl⟩; exact pad_out hr u i hi)).symm
  exact (samples_pad hr w).symm.trans (congrArg samples hw)

theorem lift_samples {S : Set (Vec r)} (h : SampleLimit S (samples v)) :
    ∃ w, Limit S w ∧ samples w = samples v := by
  obtain ⟨σ,hs⟩ := order_lift (elementary_limit (le_max_left r l) (le_max_right r l) h)
  obtain ⟨w,hw,he⟩ := project_limit _ hs
  exact ⟨w,hw,he.trans ((samples_perm _ _).trans (samples_pad _ _))⟩

end FiniteHilbert.LongScalar
