import FiniteHilbert.PencilPolarTable

/-! A failed pivot search is equivalent to dependent outputs. -/
open HilbertModality Module FiniteHilbert.IntegralTable
namespace FiniteHilbert.SymSq.Columns

variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}
variable {p q : Sym2 (Fin n)}

theorem Writes.surjective (h : Writes C A d) (hm : C.minor p q ≠ 0) :
    Function.Surjective A := by
  let u := A (basis n p)
  let v := A (basis n q)
  let Δ := u 0*v 1-u 1*v 0
  have hn : Δ ≠ 0 := by
    have he : (C.minor p q : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [h.minor_value] at he
    exact right_ne_zero_of_mul he
  intro z
  refine ⟨((z 0*v 1-z 1*v 0)/Δ) • basis n p + ((u 0*z 1-u 1*z 0)/Δ) • basis n q,?_⟩
  rw [map_add,map_smul,map_smul]
  change _ • u + _ • v = _
  funext i
  fin_cases i <;> simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one] <;>
    field_simp <;> unfold Δ <;> ring

theorem Writes.pivots_iff (h : Writes C A d) :
    C.pivots.isSome ↔ Function.Surjective A := by
  constructor
  · intro hh
    obtain ⟨⟨p,q⟩,he⟩ := Option.isSome_iff_exists.mp hh
    exact h.surjective (pivot_ne he)
  intro hs
  obtain ⟨p,q,he⟩ := h.pivots_some hs
  rw [he]
  rfl

noncomputable def projection (C : Columns n) : Projection n 2 :=
  (basis n).constr ℂ (fun p i ↦ (C p i : ℂ))

theorem writes (C : Columns n) : Writes C C.projection 1 :=
  ⟨one_ne_zero,by intros; rw [projection,Basis.constr_basis,one_mul]⟩

theorem table_test (C : Columns n) :
    C.relationTable?.isSome ↔ Function.Surjective C.projection := by
  rw [relationTable?,Option.isSome_map,C.writes.pivots_iff]

end FiniteHilbert.SymSq.Columns
