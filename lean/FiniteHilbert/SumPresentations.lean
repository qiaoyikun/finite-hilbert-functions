import FiniteHilbert.PencilFamily

/-! The presentation criterion is stable under orthogonal sums. -/
noncomputable section
open HilbertModality Module LinearMap Filter FiniteHilbert.SymSq FiniteHilbert.Congruence
open FiniteHilbert.RegularPencil FiniteHilbert.Operator
namespace FiniteHilbert.Segre.Deformation

variable {U V W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
variable {n : ℕ} {A : Projection n 2} {L M : Blocks ℂ}

def sumForm (B : Form U) (C : Form V) : Form (U × V) :=
  B.compl₁₂ (fst ℂ U V) (fst ℂ U V) + C.compl₁₂ (snd ℂ U V) (snd ℂ U V)

theorem sum_apply (B : Form U) (C : Form V) (x y : U × V) :
    sumForm B C x y = B x.1 y.1 + C x.2 y.2 := rfl

theorem sum_injective {B : Form U} {C : Form V}
    (hi : Function.Injective B) (hj : Function.Injective C) :
    Function.Injective (sumForm B C) := by
  intro x y he
  have hh (z) := DFunLike.congr_fun he z
  apply Prod.ext
  · exact hi (LinearMap.ext fun z ↦ by simpa only [sum_apply,map_zero,add_zero] using hh (z,0))
  exact hj (LinearMap.ext fun z ↦ by simpa only [sum_apply,map_zero,zero_add] using hh (0,z))

def Pair.sum (P : Pair V) (Q : Pair W) : Pair (V × W) where
  base := sumForm P.base Q.base
  next := sumForm P.next Q.next
  base_swap x y := congrArg₂ (· + ·) (P.base_swap x.1 y.1) (Q.base_swap x.2 y.2)
  next_swap x y := congrArg₂ (· + ·) (P.next_swap x.1 y.1) (Q.next_swap x.2 y.2)

theorem PolynomialPair.sum {P : ℂ → Pair V} (hp : PolynomialPair P) (Q : Pair W) :
    PolynomialPair (fun t ↦ (P t).sum Q) :=
  ⟨fun x y ↦ (hp.1 x.1 y.1).add (ScalarCurve.const (Q.base x.2 y.2)),
   fun x y ↦ (hp.2 x.1 y.1).add (ScalarCurve.const (Q.next x.2 y.2))⟩

theorem Presents.sum {P : Pair V} {Q : Pair W} {T : End ℂ U} {R : End ℂ W}
    (hp : Presents T P.base P.next) (hq : Presents R Q.base Q.next) :
    Presents (T.prodMap R) (P.sum Q).base (P.sum Q).next := by
  obtain ⟨F,f,hf,hg⟩ := hp
  obtain ⟨G,g,hu,hv⟩ := hq
  exact ⟨sumForm F G,f.prodMap g,
    fun x y ↦ congrArg₂ (· + ·) (hf x.1 y.1) (hu x.2 y.2),
    fun x y ↦ congrArg₂ (· + ·) (hg x.1 y.1) (hv x.2 y.2)⟩

end FiniteHilbert.Segre.Deformation
