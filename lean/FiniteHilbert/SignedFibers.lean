import FiniteHilbert.SignedReflection

/-!
# Each quartic fiber is one orbit of the sign involution
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

open Vertex

variable {p q : Point} {a b c d e k r s t u l : ℂ}
variable {v w z : Vertex}

variable {X : Classes H} {U : Classes TerminalQuartic.H}

theorem forget_eq {r s : Option ℂ} :
    forgetParameter s = forgetParameter r ↔ s = r ∨ s = r.map Neg.neg := by
  rcases s with _|s <;> rcases r with _|r
  · simp [forgetParameter]
  · by_cases hr : r = 0
    · simp [hr,forgetParameter]
    simp [forgetParameter,hr,Ne.symm (div_ne_zero TerminalQuartic.special_ne (pow_ne_zero 2 hr))]
  · by_cases hs : s = 0
    · simp [hs,forgetParameter]
    simp [forgetParameter,hs,TerminalQuartic.special_ne]
  by_cases hs : s = 0
  · subst s
    by_cases hr : r = 0 <;> simp [forgetParameter,hr,Ne.symm]
  by_cases hr : r = 0
  · subst r
    simp [forgetParameter,hs]
  simp only [forgetParameter,if_neg hr,if_neg hs,Option.map_some,Option.some.injEq]
  rw [div_eq_div_iff (pow_ne_zero _ hs) (pow_ne_zero _ hr),
    mul_right_inj' TerminalQuartic.special_ne,eq_comm,sq_eq_sq_iff_eq_or_eq_neg]

theorem forget_fiber : forget w = forget v ↔ w = v ∨ w = v.reverse := by
  cases v <;> cases w <;> simp [forget,Vertex.reverse,forget_eq]

theorem project_fiber {Y : Classes H} :
    project Y = project X ↔ Y = X ∨ Y = involution X := by
  obtain ⟨v,rfl⟩ := diagram.surjective X
  obtain ⟨w,rfl⟩ := diagram.surjective Y
  simp [project_diagram,forget_fiber]

theorem onto : Function.Surjective project := by
  intro U
  obtain ⟨v,rfl⟩ := TerminalQuartic.diagram.surjective U
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (v.form.I/3) (by decide : 0 < 2)
  have hv : Point.valid ⟨v.form,k⟩ := ⟨v.nonzero,by simp only [hk]; ring⟩
  obtain ⟨X,hX,_⟩ := exists_unique hv
  exact ⟨X,(v.eq_iff _).mpr (project_has hX)⟩

theorem fixed (v : Vertex) : involution (diagram v) = diagram v ↔
    v = .pure ∨ v = .triple ∨ v = .regular none ∨ v = .regular (some 0) := by
  rcases v with _|_|_|_|(_|t) <;> simp [Vertex.reverse]
  exact neg_eq_self ℂ ℂ

end FiniteHilbert.BinaryPencil
