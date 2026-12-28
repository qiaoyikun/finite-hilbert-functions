import FiniteHilbert.LinearFactor
import FiniteHilbert.ModelTables

/-! Selecting a multiplicity yields a marked form over the field of moduli if its factor is linear. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

theorem select_value (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hn : m ≤ d) (ha : selectRoot d B m = some a) :
    value B a = 0 ∧ ∃ i, mult u i = m ∧ readVector d (send φ B) (φ a) = Marked.vector u i := by
  obtain ⟨i,hi,he⟩ := level_root.mp (select_level ht hb hm hn ha)
  rw [← map_eq_zero_iff φ φ.injective,value_map,hb,← he]
  exact ⟨(value_packet _ _ _).mpr ⟨i,rfl⟩,i,hi,packet_read ht i⟩

theorem ModelTable.select (h : ModelTable hd A C (send φ B)) (hm : 0 < m) (hn : m ≤ d)
    (ha : selectRoot d B m = some a) :
    value B a = 0 ∧ ∀ k : Subfield ℂ,
      let M := moduliField k A
      φ a ∈ M ∧ HasForm M A ∧ HasForm M C := by
  obtain ⟨u,t,h₁,h₂,he,ht⟩ := h.first
  have hr := (select_value ht.1 he hm hn ha).1
  refine ⟨hr,fun k ↦ ?_⟩
  subst A C
  have hb := h.over k
  rw [he] at hb
  have hp := level_over ht.1 hb hm hn
  have hv : (levelPoly u t m).natDegree = 1 := by
    rw [level_degree ht.1]
    apply (select_some ht.1 he hm hn).mp
    rw [ha]
    rfl
  have hr' := select_level ht.1 he hm hn ha
  have hc := (level_monic u t m).coeff_natDegree
  rw [hv] at hc
  rw [eval_eq_sum_range,hv] at hr'
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,
    hc,one_mul,pow_one] at hr'
  have ha' : φ a ∈ moduliField k ((relationDiagram hd).map u) := by
    rw [eq_neg_of_add_eq_zero_right hr']
    apply Subfield.neg_mem
    obtain ⟨c,hc'⟩ := (lifts_iff_coeff_lifts _).mp hp 0
    exact hc' ▸ c.property
  exact ⟨ha',h.forms k le_rfl ha' (by rw [← value_map,hr,map_zero])⟩

theorem ModelTable.mark_tables {R : Grid ℚ} {z : ℚ}
    (h : ModelTable hd A C (send (Rat.castHom ℂ) R))
    (hm : 0 < m) (hn : m ≤ d) (hz : selectRoot d R m = some z) :
    ∃ s P, modelTables? d R z = some (s,P) ∧ s ≤ d ∧
      P.relation.Represents A ∧ P.output.Represents C :=
  h.tables_exist (h.select hm hn hz).1

end FiniteHilbert.Moments
