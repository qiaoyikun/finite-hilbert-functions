import FiniteHilbert.FiveLabels

/-! All covers and all specializations in the one-parameter diagram. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)


def Label.lower : Label → List Label
  | .zero => []
  | .power j => if j.val = 0 then [.zero] else [.power 0]
  | .quad => [.power 1,.power 2]
  | .family t => if t = some 1 then [.power 1,.power 2,.power 3] else [.power 1,.power 3]

theorem Label.targets (u v : Label) : v.tag ∈ u.tag.targets ↔ v ∈ u.lower := by
  have ht (i : Fin 4) := v.tag_power i
  have h0 : v.tag = .power 0 ↔ v = .power 0 := ht 0
  have h1 : v.tag = .power 1 ↔ v = .power 1 := ht 1
  have h2 : v.tag = .power 2 ↔ v = .power 2 := ht 2
  have h3 : v.tag = .power 3 ↔ v = .power 3 := ht 3
  have hz := v.tag_zero
  generalize v.tag = w at h0 h1 h2 h3 hz ⊢
  cases u with
  | zero => simp [tag,Tag.targets,lower]
  | power j =>
    fin_cases j <;> simp [tag,Tag.targets,lower,hz,h0]
  | quad => simp [tag,Tag.targets,lower,Finset.image_insert,h1,h2]
  | family t =>
    by_cases h : t = some 1 <;>
      simp [tag,Tag.targets,lower,h,Finset.image_insert,h1,h2,h3]

theorem arrows (u v : Label) :
    Arrow (u.point he) (v.point he) ↔ v ∈ u.lower := by
  rw [Arrow,← Label.targets,← (u.describes he).arrow (v.describes he),Tag.arrow,decide_eq_true_eq]

def Below (v u : Label) : Prop :=
  ((u = v ∨ v = .zero) ∨ (u ≠ .zero ∧ v = .power 0)) ∨ v ∈ u.lower

theorem below (u v : Label) : v.point he ≤ u.point he ↔ Below v u := by
  rw [(u.describes he).order,Below,← arrows he]
  change (((_ = _ ∨ v.point he = Label.zero.point he) ∨
    (u.point he ≠ Label.zero.point he ∧ v.point he = (Label.power 0).point he)) ∨ _) ↔ _
  simp only [(Label.injective he).eq_iff,Ne,Arrow]


instance : PartialOrder Label where
  le := Below
  le_refl u := .inl (.inl (.inl rfl))
  le_trans u v w huv hvw := by
    have h := below (e := 6) (by decide)
    exact (h w u).mp (((h _ _).mpr huv).trans ((h _ _).mpr hvw))
  le_antisymm u v huv hvu := by
    have h := below (e := 6) (by decide)
    exact Label.injective (e := 6) (by decide) (le_antisymm ((h _ _).mpr huv) ((h _ _).mpr hvu))

def diagram : Label ≃o Classes (hilbert 5 e) where
  toEquiv := equivalence he
  map_rel_iff' := fun {u v} ↦ below he v u

theorem hasse (u v : Label) : v ⋖ u ↔ v ∈ u.lower := by
  let f := diagram (e := 6) (by decide)
  exact (apply_covBy_apply_iff f).symm.trans (arrows (e := 6) (by decide) u v)

end FiniteHilbert.LongScalar.Five
