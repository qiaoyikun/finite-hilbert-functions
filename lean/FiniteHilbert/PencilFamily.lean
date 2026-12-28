import FiniteHilbert.PencilFromForms
import FiniteHilbert.RegularRecordArc

/-! An arc of symmetric pairs and its generic and special presentations. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}

def PolynomialPair (P : ℂ → Pair V) : Prop :=
  (∀ x y, ScalarCurve fun t ↦ (P t).base x y) ∧
    ∀ x y, ScalarCurve fun t ↦ (P t).next x y

variable {P : ℂ → Pair V}

theorem PolynomialPair.arc (hp : PolynomialPair P) (e : Vec n ≃ₗ[ℂ] V) :
    Arc (fun t ↦ (P t).projection e) := by
  intro x y i
  simp only [Pair.tensor_eq]
  fin_cases i
  exacts [hp.1 _ _,hp.2 _ _]

theorem represented_size {x : Classes [1,n,2]} (hx : Represents L x) : size L = n := by
  obtain ⟨A,h,_,hl⟩ := hx
  simp [hl.dim,Vec]

variable [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] {x y : Classes [1,n,2]}

theorem PolynomialPair.le (hp : PolynomialPair P) (hi : Function.Injective (P 0).base)
    {S : End ℂ V} (h0 : Presents S (P 0).base (P 0).next)
    (hm : Records S M) (hy : Represents M y)
    (hg : ∀ᶠ t in cofinite, ∃ (T : End ℂ U) (L : Blocks ℂ),
      Presents T (P t).base (P t).next ∧ Records T L ∧ Represents L x) : y ≤ x := by
  have hd : finrank ℂ (Vec n) = finrank ℂ V := by
    rw [← hm.dim,represented_size hy]
    simp [Vec]
  let e := LinearEquiv.ofFinrankEq (R := ℂ) (Vec n) V hd
  have hf := (P 0).regular e hi
  apply specialize (hp.arc e) hf (ratio_records hf ((P 0).present e h0) hm (represented_size hy)) hy
  filter_upwards [hg] with t ht
  intro h
  obtain ⟨T,L,hp',hl,hx⟩ := ht
  exact ⟨L,ratio_records h ((P t).present e hp') hl (represented_size hx),hx⟩

end FiniteHilbert.Segre.Deformation
