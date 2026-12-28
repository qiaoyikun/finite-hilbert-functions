import FiniteHilbert.PencilDrop
import FiniteHilbert.PencilMonomials
import FiniteHilbert.DualDimensions

/-!
# Dimensions of the conic pencil classes

The long chains from O1 to O8 have length five, exhausting the interval
between the dimension bound 8 and the computed bottom dimension 3. The
only remaining vertex is O7, a monomial pencil of dimension 4.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Pencils
open Fixed

variable {q : ℕ}

theorem forced (e : pencils.Vertex ≃o Classes [1,3,q])
    (h₇ : Presentation.fiberDimension (e (pencils.enum 5)) = 4)
    (h₈ : Presentation.fiberDimension (e (pencils.enum 7)) = 3) (i : Fin 8) :
    Presentation.fiberDimension (e (pencils.enum i)) = dimensions i := by
  let f := fun i ↦ Presentation.fiberDimension (e (pencils.enum i))
  have edge (i j : Fin 8) (h : j ∈ pencils.children i) : f j < f i :=
    Presentation.fiberDimension_strictMono _
      ((apply_covBy_apply_iff e).mpr ((pencils.edge_iff _ _).mpr h)).lt
  have h₁ : f 0 < 9 := SymSq.presentation_lt (by decide) _
  have h₁₂ := edge 0 1 (by decide)
  have h₂₃ := edge 1 2 (by decide)
  have h₂₄ := edge 1 3 (by decide)
  have h₃₅ := edge 2 4 (by decide)
  have h₄₅ := edge 3 4 (by decide)
  have h₅₆ := edge 4 6 (by decide)
  have h₆₈ := edge 6 7 (by decide)
  change f 5 = 4 at h₇
  change f 7 = 3 at h₈
  change f i = _
  fin_cases i
  · change f 0 = 8
    omega
  · change f 1 = 7
    omega
  · change f 2 = 6
    omega
  · change f 3 = 6
    omega
  · change f 4 = 5
    omega
  · change f 5 = 4
    omega
  · change f 6 = 4
    omega
  · change f 7 = 3
    omega

theorem output_dimensions (i : Fin 8) :
    Presentation.fiberDimension (Row.f9zero.iso (pencils.enum i)) = dimensions i :=
  forced outputDiagram lower_dimensions.1.1 lower_dimensions.2.1 i

theorem relation_dimensions (i : Fin 8) :
    Presentation.fiberDimension (Row.f11a.iso (pencils.enum i)) = dimensions i :=
  (dual_pair (pencils.enum i)).presentation.trans (output_dimensions i)

theorem full_profile (e : pencils.Vertex ≃o Classes [1,3,q])
    (he : ∀ i, Presentation.fiberDimension (e (pencils.enum i)) = dimensions i)
    (i : Fin 8) :
    let a := e (pencils.enum i)
    orbitDimension a = q*(3+q) + dimensions i ∧
    derivations a + dimensions i = 3*(3+q) := by
  let a := e (pencils.enum i)
  have hi : Presentation.fiberDimension a = dimensions i := he i
  have hd : orbitDimension a + 3*(3+q) = Presentation.fiberDimension a + (3+q)^2 :=
    Presentation.shift a
  have hp : Presentation.fiberDimension a + derivations a = 3*(3+q) :=
    (class_dimensions a _ (lawOrbit_refl _)).2
  rw [hi,show (3+q)^2 = 3*(3+q) + q*(3+q) by ring] at hd
  change orbitDimension a = _ ∧ derivations a + _ = _
  omega

variable {H : HF}

open scoped Classical in
theorem arrow_drops (e : pencils.Vertex ≃o Classes H)
    (he : ∀ i, Presentation.fiberDimension (e (pencils.enum i)) = dimensions i) :
    let a := e (pencils.enum 3)
    let b := e (pencils.enum 5)
    Arrow a b ∧ ∀ x y : Classes H, Arrow x y →
      let d := if x = a ∧ y = b then 2 else 1
      orbitDimension x - orbitDimension y = d ∧
      Presentation.fiberDimension x - Presentation.fiberDimension y = d ∧
      derivations y - derivations x = d := by
  have hd : ∀ i j, j ∈ pencils.children i →
      dimensions i - dimensions j = (if i = 3 ∧ j = 5 then 2 else 1) := by decide
  refine ⟨(apply_covBy_apply_iff e).mpr ((pencils.edge_iff _ _).mpr (by decide)),?_⟩
  intro x y hxy
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  obtain ⟨i,rfl⟩ := pencils.enum.surjective u
  obtain ⟨j,rfl⟩ := pencils.enum.surjective v
  have h : j ∈ pencils.children i :=
    (pencils.edge_iff _ _).mp ((apply_covBy_apply_iff e).mp hxy)
  simp only [← derivation_drop,Presentation.drop_eq,he,e.injective.eq_iff,
    pencils.enum.injective.eq_iff,hd i j h,and_self]

theorem pencil_profile (h : PencilFunction H) :
    ∃ e : pencils.Vertex ≃o Classes H, ∀ i,
      Presentation.fiberDimension (e (pencils.enum i)) = dimensions i := by
  rcases h with rfl | rfl
  · exact ⟨outputDiagram,output_dimensions⟩
  exact ⟨relationDiagram,relation_dimensions⟩

theorem unique_drop_two (h : PencilFunction H) :
    ∃! p : Classes H × Classes H, Arrow p.1 p.2 ∧
      orbitDimension p.1 - orbitDimension p.2 = 2 := by
  classical
  obtain ⟨e,he⟩ := pencil_profile h
  obtain ⟨ha,hall⟩ := arrow_drops e he
  refine ⟨(_, _),⟨ha,?_⟩,?_⟩
  · simpa using (hall _ _ ha).1
  rintro ⟨a,b⟩ ⟨hab,hd⟩
  have eq := (hall a b hab).1.symm.trans hd
  simp only [ite_eq_left_iff, OfNat.one_ne_ofNat,imp_false,not_not] at eq
  exact Prod.ext eq.1 eq.2

end FiniteHilbert.Pencils
