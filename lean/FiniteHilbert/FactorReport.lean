import FiniteHilbert.MarkedSelection

/-! A coefficient certificate for each marked multiplicity in the actual algebra class. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

noncomputable def factorAt (φ : K →+* ℂ) (rows : Grid K) (m : ℕ) :=
  let r := rows.getD (m-1) []
  Dense.expand φ (r.length - 1) (fun j ↦ r.getD j 0)

theorem factorAt_eq (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hn : m ≤ d) :
    factorAt φ (factors d B) m = levelPoly u t m := by
  let r := (factors d B).getD (m-1) []
  have he : r.map φ = polyRow (levelPoly u t m) := factor_row ht hb hm hn
  have hl : r.length = (levelPoly u t m).natDegree+1 := (row_entries ht hb hm hn).1
  change Dense.expand φ (r.length - 1) _ = _
  rw [hl,Nat.add_sub_cancel]
  apply Reads.eq
  refine ⟨le_rfl,fun j hj ↦ ?_⟩
  have hr : j < r.length := hl.symm ▸ Nat.lt_succ_of_le hj
  have hx := congrArg (fun l ↦ List.getD l j (0 : ℂ)) he
  change φ (r.getD j 0) = _
  rw [List.getD_eq_getElem _ _ hr]
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hr,polyRow,
    Option.map_some,Option.getD_some,List.getElem?_ofFn,dif_pos (Nat.lt_succ_of_le hj)] using hx

theorem ModelTable.product (h : ModelTable hd A C (send φ B)) :
    let Q := factorAt φ (factors d B)
    (∏ j ∈ Finset.range d, Q (j+1)) = polynomial (send φ B) ∧
      ∀ i ∈ Finset.Icc 1 d, ∀ j ∈ Finset.Icc 1 d, i ≠ j → IsCoprime (Q i) (Q j) := by
  obtain ⟨u,t,_,_,hb,ht⟩ := h.first
  constructor
  · rw [hb,polynomial_packet,← level_product ht.1]
    exact Finset.prod_congr rfl fun j hj ↦
      factorAt_eq ht.1 hb (Nat.succ_pos _) (Finset.mem_range.mp hj)
  intro i hi j hj hne
  obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
  rw [factorAt_eq ht.1 hb hi hi',factorAt_eq ht.1 hb hj hj']
  exact level_coprime ht.1 hne


theorem ModelTable.factor (h : ModelTable hd A C (send φ B))
    (k : Subfield ℂ) (hm : 0 < m) (hn : m ≤ d) :
    let M := moduliField k A
    let Q := factorAt φ (factors d B) m
    Q.Monic ∧ Q.Separable ∧ Q ∈ Polynomial.lifts M.subtype ∧ Q.natDegree ≤ d / m ∧
      ∀ z, Q.eval z = 0 → value (send φ B) z = 0 ∧
        let E := IntermediateField.adjoin M {z}
        FiniteDimensional M E ∧ Module.finrank M E ≤ Q.natDegree ∧
          HasForm E A ∧ HasForm E C := by
  obtain ⟨u,t,rfl,rfl,hb,ht⟩ := h.first
  have hs := h.over k
  rw [hb] at hs
  dsimp only
  rw [factorAt_eq ht.1 hb hm hn,hb]
  refine ⟨level_monic _ _ _,level_separable _ _ _,level_over ht.1 hs hm hn,
    level_bound ht.1 hm,fun z hz ↦ ⟨?_,level_extension hd k ht.1 hs hz⟩⟩
  obtain ⟨i,_,hi⟩ := level_root.mp hz
  exact (value_packet _ _ _).mpr ⟨i,hi⟩

end FiniteHilbert.Moments
