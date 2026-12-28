import FiniteHilbert.FactorReport

/-! Read the multiplicity of a recovered mark, including a user-supplied root. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K] {a : K}

open HilbertModality hiding X
open Parameters Descent
variable {hd : 2 ≤ d} {A : Classes (relations d)} {C : Classes (outputs d)}

theorem signal_exact (u : Fin d → ℂ) (i : Fin d) :
    (signal u i).natDegree = d - mult u i := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : d < j
    · exact coeff_eq_zero_of_natDegree_lt ((signal_degree u i).trans_lt (by omega))
    have he := signal_top (u := u) (i := i) (m := d-j) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ d),if_neg (by omega : mult u i ≠ d-j)] at he
    exact he
  rw [signal_top le_rfl,if_pos rfl]
  exact one_ne_zero

def markIndex (d : ℕ) (B : Grid K) (a : K) :=
  let v := List.ofFn (readVector d B a)
  d - last d (fun j ↦ v.getD j 0)

theorem markIndex_eq (ht : Separates u t) (hb : send φ B = packet u t)
    (ha : φ a = sample u t i) : markIndex d B a = mult u i := by
  let v := List.ofFn (readVector d B a)
  have hr : Reads φ d (fun j ↦ v.getD j 0) (signal u i) := by
    refine ⟨(signal_degree _ _).trans (Nat.sub_le _ _),fun j hj ↦ ?_⟩
    have e := readVector_map φ d B a
    rw [hb,ha,packet_read ht] at e
    have h := congrFun e ⟨j,Nat.lt_succ_of_le hj⟩
    simpa only [v,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      dif_pos (Nat.lt_succ_of_le hj),Option.getD_some,Function.comp_apply,← signal_coeff] using h
  change d - last d (fun j ↦ v.getD j 0) = _
  rw [hr.last_eq,signal_exact,Nat.sub_sub_self (mult_le u i)]

theorem ModelTable.mark_exact (h : ModelTable hd A C (send φ B))
    (ha : value B a = 0) (hm : 0 < m) (hn : m ≤ d) :
    (factorAt φ (factors d B) m).eval (φ a) = 0 ↔ markIndex d B a = m := by
  obtain ⟨u,t,_,_,hb,ht⟩ := h.first
  have he : value (packet u t) (φ a) = 0 := by rw [← hb,← value_map,ha,map_zero]
  obtain ⟨i,hi⟩ := (value_packet _ _ _).mp he
  rw [factorAt_eq ht.1 hb hm hn,markIndex_eq ht.1 hb hi.symm,← hi]
  exact distinctProduct_zero.trans (piece_sample ht.1 i)

end FiniteHilbert.Moments
