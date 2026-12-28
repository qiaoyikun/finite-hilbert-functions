import FiniteHilbert.RecognitionTheorem
import FiniteHilbert.AutomorphismDimension

/-!
# Recognition by geometric dimensions

The automorphism dimension can be measured in arbitrary coordinates
on the full unital algebra. A single extra dimension at the closed
class suffices when the algebra length is supplied.
-/

noncomputable section
open HilbertModality HilbertModality.Counts FiniteHilbert.Length.Maxima
namespace FiniteHilbert.Recognition

variable {H : HF} {q : Kind} {d i k : ℕ}

variable {K : HF} {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]

def point (h : HasHilbert A H) : Classes H :=
  Quotient.mk (algebraIsomorphism H) ⟨A,h⟩

theorem point_dimension (h : HasHilbert A H) (U : Basis ι ℂ A.carrier) :
    affineDim (Set.range (fullMatrix U U)) = natDim (derivations (point h)) := by
  rw [automorphism_dimension]
  have he : orbitDimension (point h) + derivations (point h) = radicalDim H ^ 2 :=
    (class_dimensions _ _ (lawOrbit_refl _)).1
  exact congrArg natDim (Nat.add_left_cancel ((intrinsic_dimensions h).1.trans he.symm))

theorem by_automorphisms (q : Kind) (hA : HasHilbert A H) (hB : HasHilbert B K)
    (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : Finite (Classes H)) (g : Finite (Classes K))
    (ha : ClosedOrbit (point hA)) (hb : ClosedOrbit (point hB))
    (hl : H.sum = K.sum) (hc : q.get (Length.size H) = q.get (Length.size K))
    (hr : affineDim (Set.range (fullMatrix U U)) = affineDim (Set.range (fullMatrix V V))) :
    H = K := by
  rw [point_dimension hA U,point_dimension hB V] at hr
  apply unique (q := q) (z := .lengthAut) h g ha hb
  simp only [measure,observe,hl,hc,natDim_injective hr]

omit [Fintype ι] [Fintype κ] in
theorem by_orbits (q : Kind) {a : Classes H} {b : Classes K}
    (h : Finite (Classes H)) (g : Finite (Classes K))
    (ha : ClosedOrbit a) (hb : ClosedOrbit b)
    (hl : H.sum = K.sum) (hc : q.get (Length.size H) = q.get (Length.size K))
    (ho : lawDim (orbit a) = lawDim (orbit b)) : H = K := by
  rw [orbitDimension_spec,orbitDimension_spec] at ho
  apply unique (q := q) (z := .lengthOrbit) h g ha hb
  simp only [measure,observe,hl,hc,natDim_injective ho]

theorem by_dimensions (q : Kind) (hA : HasHilbert A H) (hB : HasHilbert B K)
    (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : Finite (Classes H)) (g : Finite (Classes K))
    (ha : ClosedOrbit (point hA)) (hb : ClosedOrbit (point hB))
    (hc : q.get (Length.size H) = q.get (Length.size K))
    (ho : lawDim (orbit (point hA)) = lawDim (orbit (point hB)))
    (hr : affineDim (Set.range (fullMatrix U U)) = affineDim (Set.range (fullMatrix V V))) :
    H = K := by
  rw [point_dimension hA U,point_dimension hB V] at hr
  rw [orbitDimension_spec,orbitDimension_spec] at ho
  exact from_dimensions q h g ha hb hc (natDim_injective ho) (natDim_injective hr)

end FiniteHilbert.Recognition
