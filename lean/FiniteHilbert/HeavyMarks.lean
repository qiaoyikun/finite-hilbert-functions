import FiniteHilbert.MarkedArithmetic
import FiniteHilbert.IndependentSimple

/-! The sharp degree threshold for forgetting a marked point. The
borderline case of two equal halves has only one marked class. -/
noncomputable section
open HilbertModality hiding X
namespace FiniteHilbert.BinaryForms.Marked
open scoped Classical
open LongScalar Parameters Descent

variable {d n e r : ℕ} {v u : Vec d} {i j : Fin d}
variable {H : HF} (D : Diagram H d) (he : n+2 < e) (hn : n < d)
variable {k L : Subfield ℂ}

theorem two_halves (hb : 2*n ≤ d) (hi : Eligible n v i) (hj : Eligible n v j)
    (hne : v i ≠ v j) : mult v i = mult v j ∧ distinct v = 2 := by
  have hd : Disjoint (block v i) (block v j) := by
    apply Finset.disjoint_left.mpr
    exact fun _ h₁ h₂ ↦ hne ((mem_block.mp h₁).symm.trans (mem_block.mp h₂))
  have hc := Finset.card_union_of_disjoint hd
  have hl := Finset.card_le_univ (block v i ∪ block v j)
  rw [Fintype.card_fin] at hl
  unfold Eligible mult at hi hj
  have he := Finset.eq_univ_of_card (block v i ∪ block v j) (by rw [Fintype.card_fin]; omega)
  refine ⟨by unfold mult; omega,two_of_pair hne (fun l ↦ ?_)⟩
  have h : l ∈ block v i ∪ block v j := he.symm ▸ Finset.mem_univ l
  simpa only [Finset.mem_union,mem_block] using h

theorem heavy_vector (hb : 2*n ≤ d) (hi : Eligible n v i) (hj : Eligible n v j) :
    vector v i = vector v j := by
  by_cases he : v i = v j
  · exact same_point he
  obtain ⟨hm,hs⟩ := two_halves hb hi hj he
  exact transitive_three (by omega) hm

theorem heavy_above {D : Diagram H d} {he : n+2 < e} {x y : Space n e} {A : Classes H}
    (hb : 2*n ≤ d) (hx : Above D he x A) (hy : Above D he y A) : x = y := by
  obtain ⟨v,rfl⟩ := D.onto A
  obtain ⟨i,hi,rfl⟩ := hx.over
  obtain ⟨j,hj,rfl⟩ := hy.over
  exact (chart_eq he hi hj).mpr (heavy_vector hb hi hj)

theorem injective_iff : Function.Injective (forget D he hn) ↔ 2*n ≤ d := by
  constructor
  · intro h
    by_contra! hb
    let x : Punctured he := ⟨_,mono_ne (lower n) he (r := n) (by omega)⟩
    let y : Punctured he := ⟨_,mono_ne (lower n) he (r := d-n) (by omega)⟩
    have hm : smaller d n = smaller d (d-n) := by unfold smaller; omega
    have heq : forget D he hn x = forget D he hn y := by
      rw [forget_power D he hn (j := n) (by omega) le_rfl rfl,
        forget_power D he hn (j := d-n) (by omega) (by omega) rfl,hm]
    have hs := (mono_inj (lower n) he (r := n) (l := d-n) (by omega) (by omega)).mp
      (congrArg Subtype.val (h heq))
    omega
  intro hb x y h
  exact Subtype.ext (heavy_above hb ((graph D he hn _ _).mp h) ((graph D he hn _ _).mp rfl))

theorem surjective_iff : Function.Surjective (forget D he hn) ↔ n+1 = d := by
  constructor
  · intro h
    let v : Vec d := fun i ↦ (i.val : ℂ)
    have hi : Function.Injective v := fun _ _ ht ↦ Fin.ext (Nat.cast_injective (R := ℂ) ht)
    obtain ⟨i,hm⟩ := (image_iff D he hn v).mp (h (D.map v))
    rw [Eligible,simple_mult hi] at hm
    omega
  exact surjective D he

end FiniteHilbert.BinaryForms.Marked
