import FiniteHilbert.PencilPivots

/-! Finding pivot monomials and enumerating the remaining ones. -/
open HilbertModality Module FiniteHilbert.IntegralTable
namespace FiniteHilbert.SymSq.Columns

variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}
variable {p q : Sym2 (Fin n)}

scoped instance monomialEnum : FinEnum (Sym2 (Fin n)) :=
  FinEnum.ofSurjective Sym2.mk (fun t ↦ Sym2.inductionOn t fun i j ↦ ⟨(i,j),rfl⟩)

abbrev Keep (p q : Sym2 (Fin n)) := {t : Sym2 (Fin n) // ¬ (t = p ∨ t = q)}

def pivots (C : Columns n) : Option (Sym2 (Fin n) × Sym2 (Fin n)) :=
  (FinEnum.toList _).find? fun z ↦ decide (C.minor z.1 z.2 ≠ 0)

theorem pivot_ne (h : C.pivots = some (p,q)) : C.minor p q ≠ 0 := by
  unfold pivots at h
  have he := List.find?_some h
  exact of_decide_eq_true he

theorem Writes.pivots_some (h : Writes C A d) (ha : Function.Surjective A) :
    ∃ p q, C.pivots = some (p,q) := by
  cases he : C.pivots with
  | some z => exact ⟨_,_,rfl⟩
  | none =>
    unfold pivots at he
    obtain ⟨p,q,hp⟩ := h.minor_exists ha
    exact False.elim (List.find?_eq_none.mp he (p,q) (FinEnum.mem_toList _)
      (decide_eq_true hp))

theorem keep_card (hp : p ≠ q) :
    Fintype.card (Keep p q) = monomialCount n 2 - 2 := by
  have he : Finset.univ.filter (fun t ↦ t = p ∨ t = q) = {p,q} := by
    ext t
    simp
  unfold Keep
  rw [Fintype.card_subtype_compl,Fintype.card_subtype,he,Finset.card_pair hp,Quad.card_sym]

theorem split_sum {M : Type} [AddCommMonoid M] (hp : p ≠ q) (f : Sym2 (Fin n) → M) :
    (∑ t, f t) = (f p + f q) + ∑ t : Keep p q, f t.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t ↦ t = p ∨ t = q)]
  have he : ∀ t, t ∈ ({p,q} : Finset _) ↔ t = p ∨ t = q := by simp
  rw [← Finset.sum_subtype _ he f,Finset.sum_pair hp]

end FiniteHilbert.SymSq.Columns
