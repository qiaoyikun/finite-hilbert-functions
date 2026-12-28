import FiniteHilbert.PacketFactors

/-! The row numbered m (starting at one) is the factor for multiplicity m. -/
open Polynomial FiniteHilbert.Dense FiniteHilbert.BinaryForms
namespace FiniteHilbert.Moments

variable {K L : Type*} [Field K] [Field L] {φ : K →+* ℂ}
variable {n d j k m t : ℕ} {z : ℂ} {u : Fin d → ℂ} {i : Fin d}
variable {B : Grid K} {Y : Grid ℂ}

variable [DecidableEq K]

def trim (n : ℕ) (a : ℕ → K) : List K :=
  List.ofFn fun j : Fin (last n a+1) ↦ a j

def factors (d : ℕ) (B : Grid K) : Grid K :=
  let a := (peel d B d).2
  List.ofFn fun j : Fin d ↦ trim (height B) (get (a.getD j #[]))

noncomputable def levelPoly (u : Fin d → ℂ) (t m : ℕ) :=
  distinctProduct (level u t m)

noncomputable def polyRow (p : ℂ[X]) :=
  List.ofFn fun j : Fin (p.natDegree+1) ↦ p.coeff j

theorem trim_map {a : ℕ → K} {p : ℂ[X]} (ha : Reads φ n a p) :
    (trim n a).map φ = polyRow p := by
  rw [trim,ha.last_eq,List.map_ofFn,polyRow]
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  exact ha.coeff j ((Nat.le_of_lt_succ j.isLt).trans ha.bound)

theorem factors_correct (ht : Separates u t) (hb : send φ B = packet u t) :
    send φ (factors d B) =
      List.ofFn fun j : Fin d ↦ polyRow (levelPoly u t (j+1)) := by
  rw [send,factors,List.map_ofFn]
  refine congrArg List.ofFn (funext fun j ↦ ?_)
  exact trim_map ((peel_spec ht hb d).2.2 j j.isLt)

theorem factor_row (ht : Separates u t) (hb : send φ B = packet u t)
    (hm : 0 < m) (hd : m ≤ d) :
    ((factors d B).getD (m-1) []).map φ = polyRow (levelPoly u t m) := by
  unfold factors
  have hl : m-1 < d := by omega
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos hl,Option.getD_some]
  have he := trim_map ((peel_spec ht hb d).2.2 (m-1) hl)
  rw [Nat.sub_add_cancel hm] at he
  exact he

end FiniteHilbert.Moments
