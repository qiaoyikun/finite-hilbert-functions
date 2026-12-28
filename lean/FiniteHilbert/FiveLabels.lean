import FiniteHilbert.FiveException
import FiniteHilbert.LongScalarTagOrder

/-! Six labels and one projective line, without repetitions. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.BinaryForms
namespace FiniteHilbert.LongScalar.Five

variable {e : ℕ} {p q a b : ℂ} {s t : Option ℂ}

variable (he : 5 < e)


inductive Label
  | zero
  | power (j : Fin 4)
  | quad
  | family (t : Option ℂ)

def Label.point : Label → Classes (hilbert 5 e)
  | .zero => origin (by decide) he.le
  | .power j => monoClass (by decide) he.le j.val
  | .quad => Q he
  | .family t => R he t

def Label.tag : Label → Tag
  | .zero => .zero
  | .power j => .power j.val
  | .quad => .many {1,2}
  | .family t => .many (if t = some 1 then {1,2,3} else {1,3})

theorem Label.describes (v : Label) : Describes (d := 5) (by decide) he v.tag (v.point he) := by
  cases v with
  | zero => exact .zero
  | power j => exact .power (show j.val ≤ 5-2 by omega)
  | quad =>
    rw [tag,← pair_two]
    exact .many (by decide) (pair_many le_rfl)
  | family t =>
    rw [tag,point]
    split
    · subst t
      rw [exceptional,← pair_three]
      exact .many (by decide) (pair_many (by decide))
    rename_i hn
    obtain ⟨u,hu,h⟩ := rep he t
    rw [← ordinary he hn hu h,h]
    exact .many (by decide) hu

theorem Label.tag_zero (v : Label) : v.tag = .zero ↔ v = .zero := by
  cases v <;> simp [tag]

theorem Label.tag_power (v : Label) (j : Fin 4) :
    v.tag = .power j.val ↔ v = .power j := by
  cases v <;> simp [tag,Fin.ext_iff]

theorem Label.zero_iff (v : Label) :
    v.point he = Label.zero.point he ↔ v = .zero :=
  (v.describes he).zero_iff.symm.trans v.tag_zero

theorem Label.power_iff (v : Label) (j : Fin 4) :
    v.point he = (Label.power j).point he ↔ v = .power j :=
  ((v.describes he).power_iff (show j.val ≤ 5-2 by omega)).symm.trans (v.tag_power j)

theorem Label.injective : Function.Injective (fun v : Label ↦ v.point he) := by
  intro u v h
  cases u with
  | zero => exact ((v.zero_iff he).mp h.symm).symm
  | power j => exact ((v.power_iff he j).mp h.symm).symm
  | quad =>
    cases v with
    | zero => exact ((Label.quad).zero_iff he).mp h
    | power j => exact ((Label.quad).power_iff he j).mp h
    | quad => rfl
    | family t => exact (Q_ne_R he t h).elim
  | family t =>
    cases v with
    | zero => exact ((Label.family t).zero_iff he).mp h
    | power j => exact ((Label.family t).power_iff he j).mp h
    | quad => exact (Q_ne_R he t h.symm).elim
    | family s => exact congrArg family ((R_inj he).mp h)


theorem Label.surjective : Function.Surjective (fun v : Label ↦ v.point he) := by
  intro A
  rcases strata (by decide : 2 ≤ 5) he A with rfl|rfl|⟨j,_,hj,rfl⟩|⟨r,u,hr,hu,rfl⟩
  · exact ⟨.zero,rfl⟩
  · exact ⟨.power 0,rfl⟩
  · exact ⟨.power ⟨j,by omega⟩,rfl⟩
  have := many_length hu
  rcases (by omega : r = 2 ∨ r = 3) with rfl|rfl
  · exact ⟨.quad,(two_unique _ he (by decide) hu).symm⟩
  obtain ⟨t,ht⟩ := realized he hu
  exact ⟨.family t,ht.symm⟩

def equivalence : Label ≃ Classes (hilbert 5 e) :=
  Equiv.ofBijective (fun v : Label ↦ v.point he) ⟨Label.injective he,Label.surjective he⟩

end FiniteHilbert.LongScalar.Five
