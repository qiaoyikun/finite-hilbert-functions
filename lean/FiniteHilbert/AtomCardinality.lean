import FiniteHilbert.AtomKernel
import FiniteHilbert.AtomMatch

/-!
# The cardinality of the full order automorphism group

The exact neighbourhood of the simple roots already has enough
permutations to reach the upper bound for the whole order.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.BinaryForms.Common
open scoped Classical

variable {d i j a b : ℕ}
open Presentation Parameters Descent
variable {H G : HF} {D : Diagram H d} {E : Diagram G d}
variable {k K : Subfield ℂ} {S : Set (Classes H)} {T : Set (Classes G)}
variable (h : FieldVertices D k S) (g : FieldVertices E K T)
variable (q : S ≃o T) {J : Finset ℕ}

theorem simple_sources (hd : 4 ≤ d) :
    Nonempty (↥(exactSet h {1}) ≃ k) := by
  have hs : Exact.Fits d {1} 4 := by
    let u : Vec d := fun i ↦ (i.val : ℂ)
    have hi : Function.Injective u := fun _ _ he ↦ Fin.ext (Nat.cast_injective (R := ℂ) he)
    refine Exact.fits_iff.mpr ⟨u,by rw [simple_support hi]; exact hd,?_⟩
    have hm (i : Fin d) : mult u i = 1 := by
      have hb : block u i = {i} := by ext j; simp [mem_block,hi.eq_iff]
      rw [mult,hb,Finset.card_singleton]
    ext j
    rw [mem_sizes, Finset.mem_singleton]
    constructor
    · rintro ⟨i,rfl⟩
      rw [minor,hm,min_eq_left (by omega)]
    rintro rfl
    exact ⟨⟨0,by omega⟩,by rw [minor,hm,min_eq_left (by omega)]⟩
  apply exact_large
  rw [exact_card,if_pos hs]

def extendOne (hd : 0 < d) (J : Finset ℕ) :
    Equiv.Perm ↥(exactSet h J) ↪ (S ≃o S) where
  toFun f := extend h hd (Pi.mulSingle J f)
  inj' := (extend_injective h hd).comp (Pi.mulSingle_injective J)

open Cardinal

include h in
theorem cardinal_self (hd : 4 ≤ d) :
    #(S ≃o S) = 2 ^ #S := by
  obtain ⟨e⟩ := D.diagram_card h.split h.algebraic hd
  haveI : Infinite S := e.infinite_iff.mpr inferInstance
  obtain ⟨f⟩ := simple_sources h hd
  have he := (e.trans f.symm).permCongr
  rw [← mk_perm_eq_two_power]
  refine le_antisymm (mk_le_of_injective (f := fun q : S ≃o S ↦ q.toEquiv)
    RelIso.toEquiv_injective) ?_
  exact mk_le_of_injective ((extendOne h (by omega) {1}).injective.comp he.injective)

include h in
theorem cardinal_field (hd : 4 ≤ d) :
    #(S ≃o S) = 2 ^ Cardinal.lift.{1} #k := by
  obtain ⟨e⟩ := D.diagram_card h.split h.algebraic hd
  have hc := Cardinal.mk_congr_lift e
  rw [Cardinal.lift_id'] at hc
  rw [cardinal_self h hd,hc]

def composeRight (q : S ≃o T) : (S ≃o S) ≃ (S ≃o T) where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  left_inv p := by ext x; simp
  right_inv p := by ext x; simp

include h in
theorem cardinal_between (hd : 4 ≤ d) (t : S ≃o T) :
    #(S ≃o T) = 2 ^ Cardinal.lift.{1} #k := by
  rw [← Cardinal.mk_congr (composeRight t),cardinal_field h hd]

end FiniteHilbert.BinaryForms.Common
