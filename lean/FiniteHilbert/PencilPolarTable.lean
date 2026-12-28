import FiniteHilbert.PolarElimination
import FiniteHilbert.EncodeEntry
import FiniteHilbert.PolarDescent

/-! Integer tables for the polar of any integral pencil.
A failed pivot search detects dependence. -/
open HilbertModality Module FiniteHilbert.IntegralTable
namespace FiniteHilbert.SymSq.Columns

variable {n r : ℕ} {C : Columns n} {A : Projection n 2} {d : ℂ}
variable {a : Classes [1,n,2]} {B : Projection n r}
variable {p q : Sym2 (Fin n)}

def remainder (C : Columns n) (p q : Sym2 (Fin n)) (i j : Fin n) : Entry (Keep p q) :=
  encode fun t ↦ C.eliminate p q s(i,j) t.val

def relationTable? (C : Columns n) : Option IntegralTable :=
  C.pivots.map fun z ↦ tableZ (C.remainder z.1 z.2)

variable {b : Classes [1,n,r]}

theorem Writes.remainder_correct (h : Writes C A d) (ha : law A ∈ orbit a)
    (hd : DualPair a b) (hp : C.minor p q ≠ 0) :
    (tableZ (C.remainder p q)).Represents b := by
  obtain ⟨B,hB,he⟩ := perp_projection (surj_of_orbit ha) hd.sum
  let V : Keep p q → Vec r := fun t ↦ (C.minor p q : ℂ)⁻¹ • B (basis n t.val)
  have hc : Fintype.card (Keep p q) = r := by
    rw [keep_card (distinct hp),← hd.sum]
    omega
  apply tableZ_correct _ B hB (hd.other ha hB he) V hc
  intro i j
  have hn : (C.minor p q : ℂ) ≠ 0 := by exact_mod_cast hp
  have h0 (l) : (∑ t, (C.weighted t l : ℂ) • (B (basis n t))) = 0 := h.relation he l
  have hv := eliminate_sum (w := fun t ↦ B (basis n t)) h0 (distinct hp) s(i,j)
  rw [remainder,eval_encode]
  simp only [V,smul_comm _ (C.minor p q : ℂ)⁻¹,← Finset.smul_sum]
  rw [hv,inv_smul_smul₀ hn]

theorem Writes.relation_correct (h : Writes C A d) (ha : law A ∈ orbit a)
    (hd : DualPair a b) :
    ∃ T, C.relationTable? = some T ∧ T.Represents b := by
  obtain ⟨p,q,hp⟩ := h.pivots_some (surj_of_orbit ha)
  exact ⟨_,by rw [relationTable?,hp]; rfl,h.remainder_correct ha hd (pivot_ne hp)⟩

end FiniteHilbert.SymSq.Columns
