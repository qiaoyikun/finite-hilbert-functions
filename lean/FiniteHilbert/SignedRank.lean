import FiniteHilbert.CubicMinors

/-!
# Rank and all six minors of the input matrix
-/
noncomputable section
open HilbertModality HilbertModality.Binary Module
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

variable {A : LocalModel} {x y z u v : A.carrier}
variable {f g : Dual ℂ A.carrier}

variable {r s r' s' : Four}

def Four.entry (r : Four) : Fin 4 → ℂ := ![r.x,r.y,r.z,r.w]

def minor (r s : Four) (i j : Fin 4) :=
  bracket (r.entry i) (r.entry j) (s.entry i) (s.entry j)

def FullRank (r s : Four) : Prop := ∃ i j, minor r s i j ≠ 0

theorem minor_swap (r s : Four) (i j : Fin 4) : minor r s j i = -minor r s i j := by
  simp [minor,bracket,neg_sub]

theorem tag_eq (h : tag r s = tag r' s') (i j : Fin 4) : minor r s i j = minor r' s' i j := by
  have e01 : minor r s 0 1 = minor r' s' 0 1 := congrArg (fun p ↦ p.form.a) h
  have e02 : minor r s 0 2 = minor r' s' 0 2 :=
    (tag02 r s).trans ((congrArg (fun p ↦ 2*p.form.b) h).trans (tag02 r' s').symm)
  have e03 : minor r s 0 3 = minor r' s' 0 3 :=
    (tag03 r s).trans ((congrArg (fun p ↦ 3*(p.form.c+p.sign)) h).trans (tag03 r' s').symm)
  have e12 : minor r s 1 2 = minor r' s' 1 2 :=
    (tag12 r s).trans ((congrArg (fun p ↦ p.form.c-p.sign) h).trans (tag12 r' s').symm)
  have e13 : minor r s 1 3 = minor r' s' 1 3 :=
    (tag13 r s).trans ((congrArg (fun p ↦ 2*p.form.d) h).trans (tag13 r' s').symm)
  have e23 : minor r s 2 3 = minor r' s' 2 3 := congrArg (fun p ↦ p.form.e) h
  have rev {i j} (hh : minor r s i j = minor r' s' i j) : minor r s j i = minor r' s' j i := by
    rw [minor_swap r s i j,minor_swap r' s' i j,hh]
  fin_cases i <;> fin_cases j
  all_goals first | assumption | (apply rev; assumption) | simp [minor,bracket]

theorem full_iff (r s : Four) : FullRank r s ↔ (tag r s).form ≠ 0 := by
  constructor
  · rintro ⟨i,j,hij⟩ he
    have h := plucker r s
    rw [he] at h
    have hz : (tag r s).sign = 0 := by
      change (⟨0,0,0,0,0⟩ : Q).I = _ at h
      simpa [Q.I] using h.symm
    let z : Four := ⟨0,0,0,0⟩
    have h₀ : tag r s = tag z z := by
      apply Point.ext
      · rw [he]
        change (⟨0,0,0,0,0⟩ : Q) = _
        simp [z,tag,bracket]
      rw [hz]
      simp [z,tag,bracket]
    exact hij ((tag_eq h₀ i j).trans (by simp [minor,bracket,mul_comm]))
  intro he
  by_contra hn
  have h (i j : Fin 4) : minor r s i j = 0 := not_ne_iff.mp fun h ↦ hn ⟨i,j,h⟩
  apply he
  change (⟨minor r s 0 1,minor r s 0 2/2,(minor r s 0 3 + 3*minor r s 1 2)/6,
    minor r s 1 3/2,minor r s 2 3⟩ : Q) = ⟨0,0,0,0,0⟩
  simp [h]

end FiniteHilbert.BinaryPencil
