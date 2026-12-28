import FiniteHilbert.SingularMinorTypes
import FiniteHilbert.MinorChoice

/-! The two rank tests can be applied to the first nonzero sampled column. -/
open HilbertModality Module FiniteHilbert.SymSq FiniteHilbert.SymSq.Minors
namespace FiniteHilbert.Segre.Four.Probe

variable {R : Type} [CommRing R]
variable [DecidableEq R] (A B : Gram R)

def cubicRank := qrank (hessian (select (cubic A B)))
def quadraticRank := qrank (coefficients (select (quadratic A B)))

variable (φ : R →+* ℂ) (hφ : Function.Injective φ) {i : Fin 8}

include hφ

theorem cubic_correct (hi : i.val < 5)
    (ha : law (systemOf φ A B) ∈ orbit (fixed (ternaryIndex i))) :
    cubicRank A B = typeThree i := by
  have hw : width (systemOf φ A B) 3 = 1 :=
    (congrArg Prod.snd (fixed_width ha)).trans (ternary_three i hi)
  obtain ⟨F,hf,hn,he⟩ := select_spec φ hφ complete_triples three_inj (cubic A B)
    (map_cubic A B φ) (by rw [hw]; decide)
  rw [cubicRank,map_qrank φ hφ,map_hessian,he]
  exact cubic_type hi ha hf hn

theorem quadratic_correct (hi : 6 ≤ i.val)
    (ha : law (systemOf φ A B) ∈ orbit (fixed (ternaryIndex i))) :
    quadraticRank A B = if i = 6 then 2 else 1 := by
  have hw : width (systemOf φ A B) 2 = 1 :=
    (congrArg Prod.fst (fixed_width ha)).trans (ternary_two i hi)
  obtain ⟨F,hf,hn,he⟩ := select_spec φ hφ complete_pairs two_inj (quadratic A B)
    (map_quadratic A B φ) (by rw [hw]; decide)
  rw [quadraticRank,map_qrank φ hφ,map_coefficients,he]
  exact quadratic_type hi ha hf hn

end FiniteHilbert.Segre.Four.Probe
