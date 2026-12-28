import FiniteHilbert.MonomialBasis
import FiniteHilbert.MonomialEvaluation
import FiniteHilbert.Classes

/-! Realize the spanning alphabet on a minimal system of generators. -/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial

variable {A : LocalModel} {H : HF} {d n : ℕ}

theorem alphabet_of_generators {β : Law d} (hm : ModelsLaw A β) (ha : HasHilbert A H)
    (g : Poly n →ₐ[ℂ] A.carrier) (hs : Function.Surjective g)
    (hg : ∀ i, g (MvPolynomial.X i) ∈ maximal A) :
    Nonempty (Alphabet n (lastDegree H) β) := by
  classical
  obtain ⟨f,hi,hr,hm⟩ := hm
  let v := fun w : Word n ↦ if w = 0 then 0 else Function.invFun f (g (mon w))
  have he (w : Word n) (hw : w ≠ 0) : f (v w) = g (mon w) := by
    rw [show v w = _ from if_neg hw]
    apply Function.invFun_eq
    change g (mon w) ∈ LinearMap.range f
    rw [hr,powerSpace]
    exact Ideal.pow_le_pow_right (Multiset.card_pos.mpr hw) (mem_power g hg w)
  refine ⟨v,by simp [v],?_,?_,?_⟩
  · intro u w hu hw
    have hz : u+w ≠ 0 := Multiset.card_pos.mp (by
      rw [Multiset.card_add]; exact Nat.add_pos_left (Multiset.card_pos.mpr hu) _)
    apply hi
    rw [he _ hz,mon_add,map_mul,hm,he _ hu,he _ hw]
  · intro w hw
    have hs := Ideal.pow_le_pow_right hw (mem_power g hg w)
    rw [ha.2.2.1,Ideal.mem_bot] at hs
    apply hi
    rw [he _ (Multiset.card_pos.mp (Nat.zero_lt_of_lt hw)),map_zero,hs]
  rw [← Submodule.map_le_map_iff_of_injective hi,Submodule.map_top,hr,Submodule.map_span]
  refine (positive_span g hs hg).trans (Submodule.span_mono ?_)
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,⟨w,rfl⟩,he w hw⟩

theorem minimal_alphabet (a : Classes H) :
    Nonempty (Alphabet (embDim H) (lastDegree H) (rep a).val) := by
  obtain ⟨g,hs,hg⟩ := presentation a.out.property
  exact alphabet_of_generators (rep_models a) a.out.property g hs hg

end FiniteHilbert.Monomial
