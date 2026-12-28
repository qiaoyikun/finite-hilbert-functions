import FiniteHilbert.AutomorphismDimension
import FiniteHilbert.Counting
import FiniteHilbert.Descent
import FiniteHilbert.Immediate
import FiniteHilbert.LengthComponents
import FiniteHilbert.LocusDimensions
import FiniteHilbert.NineDimensions
import FiniteHilbert.OrderCancellation
import FiniteHilbert.OrderDensity
import FiniteHilbert.OrderTables
import FiniteHilbert.Parameter
import FiniteHilbert.PeakExceptions
import FiniteHilbert.PureBoundaries
import FiniteHilbert.RecognitionGeometry
import FiniteHilbert.RecognitionSharp
import FiniteHilbert.Saturated
import FiniteHilbert.StretchDimensions
import FiniteHilbert.TerminalShifts
import FiniteHilbert.TerminalSize

/-!
# Finite degeneration orders of local Artinian algebras

Run `lake env lean FiniteHilbert/Orders.lean` from the Lean project.
Here `H` includes the initial 1. Its length as an algebra is `H.sum`.
`Classes H` is the quotient of unital local complex algebras by isomorphism.
The paper writes A → B for `Arrow A B`, i.e. B is covered by A.

Each order isomorphism below sends labels to actual classes. The underlying
multiplication tables are available from `Row.tableZ`. All dimensions are
Zariski dimensions. The names after the section headings match the paper.
-/

noncomputable section
open HilbertModality Filter Topology Asymptotics
namespace FiniteHilbert.Orders

variable {H K : HF}

/-! ## 1. The list and the counts -/

/-- Theorem 1.1. An empty locus is excluded. Each order, every arrow, the two counts,
all maximal lengths and a finite free integral form for each class. -/
theorem classification (H : HF) :
    (Nonempty (Classes H) ∧ Finite (Classes H) ↔ Nonempty (Row H)) ∧
    ∀ r : Row H, Nonempty (r.diagram.V ≃o Classes H) ∧
      (∀ x y, Arrow (r.iso x) (r.iso y) ↔ Arrow x y) ∧
      (∀ x y, r.iso y ≤ r.iso x ↔ Relation.ReflTransGen Arrow x y) ∧
      Length.size H = r.numbers ∧
      (∀ m, HasLength (Classes H) m ↔ m ∈ r.heights) ∧
      ∀ a : Classes H, Descent.HasForm ℤ a :=
  ⟨(classification_theorem H).1, fun r ↦
    ⟨⟨r.iso⟩, r.arrow_iff, fun x y ↦ r.iso.le_iff_le.trans (reach_iff x y).symm,
      Length.size_of_row r, r.hasLength_iff, Descent.finite_integral r.finite⟩⟩

#print Row
#print Row.numbers
#print Row.heights
#print table
#check table_correct
#check namedOrder
#print Descent.HasForm
#check Row.tableZ_iff
#check SparseTable.Represents.integral_form

/-- Corollary 1.2. Both models, with the exception stated on the Hilbert function. -/
theorem components (r : Row H) :
    Nat.card {a : Classes H // ClosedOrbit a} = 1 ∧
    Nat.card {a : Classes H // IsClosed (Presentation.fiber a)} = 1 ∧
    ((equations (X H)).IsPrime ↔ ¬ Exceptional H) ∧
    (IsIrreducible (Set.univ : Set (Presentation.Space H)) ↔ ¬ Exceptional H) ∧
    Nat.card (Components H) = (if r.peaks = 2 then 2 else 1) ∧
    Nat.card ↥(irreducibleComponents (Presentation.Space H)) = Nat.card (Components H) ∧
    (r.peaks = 2 ↔ ∃ s, 1 ≤ s ∧ H = [1,3,2] ++ block 1 s) := by
  refine ⟨r.closed, (presentation_corollary r).1, (law_corollary r).2.2.1,
    (presentation_corollary r).2.1, ?_, (Nat.card_congr (Presentation.componentsEquiv H)).symm,
    r.two_iff⟩
  rw [r.components]
  split
  · assumption
  · exact r.one_iff.mpr (mt r.two_iff.mpr (by assumption))

/-! ## 2. Coordinates and dimension -/

#check intermediate_in_locus
#check ofLaw_arrow_iff
#check saturated

/-- Lemma 2.1. The first equivalence compares ideals to law classes.
For the second, continuity at the limit suffices for the local choice. -/
theorem closureCriterion {P : Type*} [TopologicalSpace P] (F : P → LawSpace H)
    (hf : Continuous F) (a b : LawSpace H) (s : LawSpace H → P) (hs : ContinuousAt s b)
    (he : ∀ᶠ z in 𝓝 b, (F (s z)).val ∈ lawOrbit z.val) :
    (∀ U V : Presentation.Space H,
      U ∈ closure {I : Presentation.Space H | I.J ∈ idealOrbit H V.J} ↔
      Presentation.classOf U ≤ Presentation.classOf V) ∧
    (Degenerates a.val b.val ↔
      ∃ p, (F p).val ∈ lawOrbit b.val ∧ p ∈ closure {t | (F t).val ∈ lawOrbit a.val}) :=
  ⟨Presentation.ideal_order, Moduli.parameter_criterion F hf a b s hs he⟩

/-- The same derivation dimension controls both orbits, including the field. -/
theorem dimensions (a : Classes H) :
    orbitDimension a + derivations a = (radicalDim H)^2 ∧
    Presentation.fiberDimension a + derivations a = embDim H * radicalDim H :=
  class_dimensions a _ (lawOrbit_refl _)

#check intrinsic_dimensions
#check automorphism_dimension
#check Presentation.drop_eq

/-! ## 3. Complementary last layers, rank chains and pencils -/

open Terminal in
/-- Annihilators give an order isomorphism. Write the shifts as equalities of sums
so that natural subtraction never truncates a negative change. -/
theorem terminalDuality {n d q r : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (hs : q + r = monomialCount n d) :
    let H := profile n d q
    let K := profile n d r
    idealDim H (Y H) = natDim (r*q) ∧
    ∃ e : Classes H ≃o Classes K, ∀ a,
      Presentation.fiberDimension (e a) = Presentation.fiberDimension a ∧
      derivations (e a) + n*q = derivations a + n*r ∧
      orbitDimension (e a) + q*(radicalDim H + radicalDim K - n) =
        orbitDimension a + r*(radicalDim H + radicalDim K - n) := by
  let h := paired hn hd hq hr hs
  refine ⟨by simpa only [last_size] using (shape hn hd hq hs).ideal_dimension,
    h.orderIso, fun a ↦ ⟨h.fiber_eq a, ?_⟩⟩
  rcases le_total q r with hqr | hrq
  · have e := h.dual_shifts (by simpa only [last_size] using hqr) a
    rw [last_size, last_size, emb _ _ hd, Nat.mul_sub, Nat.sub_mul] at e
    have := Nat.mul_le_mul_left n hqr
    have := Nat.mul_le_mul_right
      (radicalDim (profile n d q) + radicalDim (profile n d r) - n) hqr
    change derivations (h.dual a) + _ = _ ∧ orbitDimension (h.dual a) + _ = _
    omega
  have e := h.flip.dual_shifts (by simpa only [last_size] using hrq) (h.dual a)
  rw [h.dual_dual, last_size, last_size, emb _ _ hd, Nat.mul_sub, Nat.sub_mul,
    Nat.add_comm (radicalDim (profile n d r))] at e
  have := Nat.mul_le_mul_left n hrq
  have := Nat.mul_le_mul_right
    (radicalDim (profile n d q) + radicalDim (profile n d r) - n) hrq
  change derivations (h.dual a) + _ = _ ∧ orbitDimension (h.dual a) + _ = _
  omega

#check Terminal.Shape.planes
#check Terminal.Shape.chart_dimension
#check Terminal.Paired.image_closure

/-- Proposition 3.1. In F3 add one to the zero-based index of the rank. -/
theorem rankChains :
    Nonempty (Fin 1 ≃o Classes [1]) ∧
    (∀ n e, 1 ≤ n → 1 ≤ e → Nonempty (Fin 1 ≃o Classes (fullSequence n e))) ∧
    (∀ n s, 2 ≤ n → 1 ≤ s → Nonempty (Fin n ≃o Classes ([1,n] ++ block 1 s))) ∧
    (∀ n, 3 ≤ n → Nonempty (Fin n ≃o Classes [1,n,(n+1).choose 2 - 1])) :=
  ⟨⟨Row.field.iso⟩, fun n e hn he ↦ ⟨(Row.f1 n e hn he).iso⟩,
    fun n s hn hs ↦ ⟨(Row.f2 n s hn hs).iso⟩, fun n hn ↦ ⟨(Row.f3 n hn).iso⟩⟩

#check Stretch.cover_drop
#check OneQuadric.cover_drop

/-- Proposition 3.2. The same labels and order for the output and relation pencils. -/
theorem pencils :
    Nonempty (Fixed.pencils.Vertex ≃o Classes [1,3,2]) ∧
    Nonempty (Fixed.pencils.Vertex ≃o Classes [1,3,4]) ∧
    Nonempty (Classes [1,3,2] ≃o Classes [1,3,4]) :=
  ⟨⟨Pencils.outputDiagram⟩, ⟨Pencils.relationDiagram⟩,
    ⟨Pencils.outputDiagram.symm.trans Pencils.relationDiagram⟩⟩

#check Pencils.dual_pair
#check Pencils.output_dimensions
#check Pencils.relation_dimensions
#check Pencils.arrow_drops
#check arrows_pencils

/-- The opening example and the two specializations tested in §3.
The enumeration has O₇ in slot 5, immediately before O₆. -/
theorem pencilExamples :
    let P := fun i : Fin 8 ↦ Pencils.outputDiagram (Fixed.pencils.enum i)
    (∀ x : Classes [1,3,2], Dense ({x} : Set _) ↔ x = P 0) ∧
    Arrow (P 3) (P 5) ∧ ¬ P 5 ≤ P 4 := by
  dsimp only
  refine ⟨fun x ↦ ⟨fun h ↦ ?_, ?_⟩, ?_, ?_⟩
  · rw [dense_iff_closure_eq, Moduli.closure_singleton] at h
    have hx : Row.f9zero.largestClass ≤ x := Set.mem_Iic.mp (h.symm ▸ Set.mem_univ _)
    exact le_antisymm (Row.f9zero.largest_maximal hx) hx
  · rintro rfl
    exact Row.f9zero.largest_dense.mpr (Row.f9zero.one_iff.mp rfl)
  · exact (apply_covBy_apply_iff Pencils.outputDiagram).mpr
      ((Fixed.pencils.edge_iff _ _).mpr (by decide))
  · rw [Pencils.outputDiagram.le_iff_le]
    change ¬((5 : Fin 8) = 4 ∨ 5 ∈ Fixed.pencils.below 4)
    decide

/-! ## 4. Two generators -/

/-- Proposition 4.1. The paper's a is t+1. All three finite ranges. -/
theorem binary (t : ℕ) (ht : 1 ≤ t) :
    Nonempty (Fin (t+1) ≃o Classes ([1,2] ++ block 2 t)) ∧
    Nonempty ((Binary.ladder t).V ≃o Classes ([1,2] ++ block 2 t ++ [1])) ∧
    ∀ s, 2*t ≤ s →
      Nonempty ((Binary.triangle t).V ≃o Classes ([1,2] ++ block 2 t ++ block 1 s)) :=
  ⟨⟨(Row.f4zero t ht).iso⟩, ⟨(Row.f4one t ht).iso⟩, fun s hs ↦ ⟨(Row.f4long t s ht hs).iso⟩⟩

open Binary in
/-- A cover increments just one coordinate. Put (j,m) = (1,t) for the
long triangle, or (t,1) for the two rows U,V with index i = k+1.
The isomorphism in Proposition 4.1 transports this to algebra classes. -/
theorem gridArrows (j m : ℕ) (x y : (rows j m).V) :
    Arrow x y ↔
      ((coords j m y).1 = (coords j m x).1 + 1 ∧ (coords j m y).2 = (coords j m x).2) ∨
      ((coords j m y).1 = (coords j m x).1 ∧ (coords j m y).2 = (coords j m x).2 + 1) := by
  let ρ (v : (rows j m).V) := 2*(j+m)+1 - (coords j m v).1 - (coords j m v).2
  have hi : StrictMono ρ := by
    intro v w h
    rw [lt_iff_le_not_ge, grid_order, grid_order, Prod.le_def, Prod.le_def] at h
    have := bounds j m v
    have := bounds j m w
    dsimp [ρ]
    omega
  have hs := (grid_tight j m 0 hi (fun _ _ ↦ Nat.zero_le _) (by
    intro v hv
    simp only [ρ,hv]
    omega)).2
  constructor
  · intro h
    have he := hs h
    have hl := (grid_order j m x y).mp h.lt.le
    rw [Prod.le_def] at hl
    have := bounds j m y
    dsimp [ρ] at he
    omega
  intro h
  refine ⟨?_,fun z hy hx ↦ ?_⟩
  · rw [lt_iff_le_not_ge, grid_order, grid_order, Prod.le_def, Prod.le_def]
    omega
  have hz := hi hy
  have hz' := hi hx
  dsimp [ρ] at hz hz'
  omega

#check Binary.bounds
#check Binary.find
#check Binary.Middle.limits

/-- Proposition 4.2. F5 includes the terminal cubic. F6 needs two or more ones. -/
theorem scalar :
    (∀ s, 1 ≤ s → Nonempty (Fin 3 ≃o Classes ([1,2,3] ++ block 1 s))) ∧
    (∀ s, 2 ≤ s → Nonempty (Fixed.f6.Vertex ≃o Classes ([1,2,3,4] ++ block 1 s))) :=
  ⟨fun s hs ↦ ⟨(Row.f5 s hs).iso⟩, fun s hs ↦ ⟨(Row.f6 s hs).iso⟩⟩

#check arrows_f6

/-- Proposition 4.3. The case of three ones is deliberately absent. -/
theorem cubicPencil :
    Nonempty (Fixed.f7short.Vertex ≃o Classes [1,2,3,2,1,1]) ∧
    ∀ s, 4 ≤ s → Nonempty (Fixed.f7long.Vertex ≃o Classes ([1,2,3,2] ++ block 1 s)) :=
  ⟨⟨Row.f7short.iso⟩, fun s hs ↦ ⟨(Row.f7long s hs).iso⟩⟩

#check arrows_f7short
#check arrows_f7long

/-- Proposition 4.4. The three cutoffs are e = 3, 4, 5. -/
theorem cubic :
    Nonempty (Fixed.f8_1.Vertex ≃o Classes [1,2,3,3]) ∧
    Nonempty (Fixed.f8_2.Vertex ≃o Classes [1,2,3,3,3]) ∧
    Nonempty (Fixed.f8_3.Vertex ≃o Classes [1,2,3,3,3,3]) :=
  ⟨⟨Row.f8a.iso⟩, ⟨Row.f8b.iso⟩, ⟨Row.f8c.iso⟩⟩

#check arrows_f8_1
#check arrows_f8_2
#check arrows_f8_3

private theorem offTable (h : Admissible H) (hf : ¬FiniteTemplate H) :
    Nonempty (Classes H ≃ ℂ) := off_list h (mt finiteTemplate_of_shape hf)

private theorem entry {n : ℕ × ℕ} (r : Row K) (he : K = H) (hn : r.numbers = n) :
    Length.size H = n := he ▸ (Length.size_of_row r).trans hn

/-- For a = 3 the two missing tails between s = 1 and s = 4 have continuum many classes. -/
theorem binaryExamples :
    Length.size [1,2,2,2,1] = (7,8) ∧
    Nonempty (Classes [1,2,2,2,1,1] ≃ ℂ) ∧
    Nonempty (Classes [1,2,2,2,1,1,1] ≃ ℂ) ∧
    Length.size [1,2,2,2,1,1,1,1] = (9,11) :=
  ⟨entry (Row.f4one 2 (by decide)) (by decide) (by decide),
    offTable (by unfold Admissible; decide) (by unfold FiniteTemplate; decide),
    offTable (by unfold Admissible; decide) (by unfold FiniteTemplate; decide),
    entry (Row.f4long 2 4 (by decide) (by decide)) (by decide) (by decide)⟩

/-! ## 5. Three generators -/

/-- Proposition 5.1. A positive tail gives the eighteen-vertex order. -/
theorem tails (s : ℕ) (hs : 1 ≤ s) :
    Nonempty (Fixed.f9tail.Vertex ≃o Classes ([1,3,2] ++ block 1 s)) :=
  ⟨(Row.f9tail s hs).iso⟩

open Nine Presentation in
/-- Proposition 5.1 and the component dimensions of §6. Here s = t+1 and e = t+3. -/
theorem meeting (t : ℕ) :
    (∀ U, Maximal (IrreducibleIn (F t)) U ↔
      U = orbitClosure (R₂ t) ∨ U = orbitClosure (S₁ t)) ∧
    (∀ U, U ∈ irreducibleComponents (Space (F t)) ↔
      U = closure (fiber (R₂ t)) ∨ U = closure (fiber (S₁ t))) ∧
    orbitClosure (R₂ t) ∩ orbitClosure (S₁ t) = orbitClosure (B₂ t) ∧
    closure (fiber (R₂ t)) ∩ closure (fiber (S₁ t)) = closure (fiber (B₂ t)) ∧
    downCounts (R₂ t) = (14,23) ∧ downCounts (S₁ t) = (12,18) ∧
    downCounts (B₂ t) = (8,10) ∧
    idealDim (F t) (Space.J '' closure (fiber (R₂ t))) = natDim (2*(t+3)+4) ∧
    idealDim (F t) (Space.J '' closure (fiber (S₁ t))) = natDim (2*(t+3)+3) ∧
    idealDim (F t) (Space.J '' (closure (fiber (R₂ t)) ∩ closure (fiber (S₁ t)))) =
      natDim (2*(t+3)+2) := by
  obtain ⟨_, L, _, _, I, _⟩ := component_intersection t
  obtain ⟨hR,hS,hB⟩ := down_counts t
  exact ⟨law_components t, ideal_components t, L, I, hR, hS, hB, ideal_component_dimensions t⟩

#check Nine.component_intersection
#check Nine.law_component_dimensions
#check arrows_f9tail

open Nine Presentation in
/-- In particular t = 1 is the noncontainment in length eight. -/
theorem noncontainment (t : ℕ) :
    ¬ closure (fiber (S₁ t)) ⊆ closure (fiber (R₂ t)) := by
  obtain ⟨_, hs, hne⟩ := Nine.maxima t
  obtain ⟨I, hI⟩ := classOf_surjective _ (S₁ t)
  intro h
  have hsr := (mem_orbit_closure I (R₂ t)).mp (h ((mem_orbit_closure I (S₁ t)).mpr hI.le))
  rw [hI] at hsr
  exact hne (le_antisymm (hs hsr) hsr)

/-- Proposition 5.2. The index of the layered order is k-3. -/
theorem layers (k : ℕ) (hk : 3 ≤ k) (hm : k % 3 ≠ 2) :
    Nonempty ((Ternary.layers (k-3)).V ≃o Classes ([1,3] ++ block 2 (k-1))) := by
  rw [show k - 1 = k - 3 + 2 by omega]
  exact ⟨Ten.diagram (k-3) (by omega)⟩

#check Ten.chart_order
#check arrows_body
#check arrows_terminal
#check lastJoin

/-! ## 6. The remaining ternary orders and dimensions -/

/-- Proposition 6.1. -/
theorem hypersurface : Nonempty (Fin 7 ≃o Classes [1,3,5,7]) := ⟨Row.f11b.iso⟩

/-- Proposition 6.2. -/
theorem pair (s : ℕ) (hs : 2 ≤ s) :
    Nonempty (Fixed.f12.Vertex ≃o Classes ([1,3,6] ++ block 1 s)) :=
  ⟨(Row.f12 s hs).iso⟩

#check arrows_f12

/-- Theorem 6.3. The table gives all three dimensions. On the set of covers
with drop greater than one, the drop is a bijection onto the stated interval. -/
theorem orbitTable (r : Row H) :
    (∀ v, Presentation.fiberDimension (r.iso v) = r.dimension v) ∧
    (∀ v, Calculator.dimensionData H (r.dimension v) = Calculator.dimensionsOf (r.iso v)) ∧
    Set.BijOn Drops.value (Drops.large H) (Set.Icc 2 (r.largeCount+1)) :=
  ⟨r.dimension_eq, r.dimensions, r.large_bij⟩

#print Row.dimension
#print Calculator.dimensionData
#print Row.largeCount
#check Row.drop

/-- The columns in Theorem 6.3. Section 3 uses rank chains and pencils instead. -/
def extra : Row H → Option ℕ
  | .field | .f1 .. | .f2 .. | .f3 .. | .f9zero | .f11a => none
  | .f11b | .f12 .. => some 1
  | _ => some 0

open Presentation in
/-- Theorem 6.3 in rank notation. The last entry of the table is p₀.
The rank starts at zero and increases by one on each upward edge. -/
theorem rankFormula (r : Row H) {δ : ℕ} (h : extra r = some δ) :
    ∃ ρ : r.diagram.V → ℕ, UnitSteps ρ ∧ ρ r.smallest = 0 ∧
      ∀ v, fiberDimension (r.iso v) =
        (table r).2.2.2 + ρ v + if ρ v = 0 then 0 else δ := by
  by_cases hz : δ = 0
  · subst δ
    have hu : r.largeCount = 0 := by
      cases r <;> first | rfl | simp [extra] at h
    let p (v : r.diagram.V) := fiberDimension (r.iso v)
    have hb (v) : p r.smallest ≤ p v :=
      (fiberDimension_strictMono H).monotone (r.smallest_le _)
    refine ⟨fun v ↦ p v - p r.smallest, ?_, Nat.sub_self _, fun v ↦ ?_⟩
    · intro x y hxy
      have he := (r.unit_iff.mpr hu) ((apply_covBy_apply_iff r.iso).mpr hxy)
      have hd : orbitDimension (r.iso y) - orbitDimension (r.iso x) = p y - p x :=
        drop_eq _ _
      have := hb x
      change p x - p r.smallest + 1 = p y - p r.smallest
      omega
    · have he : p r.smallest = (table r).2.2.2 :=
        (table_correct r).2.2.2 _ ((r.closed_iff _).mpr rfl)
      rw [← he, Nat.add_sub_of_le (hb v)]
      split <;> rfl
  cases r with
  | f11b =>
    obtain rfl : δ = 1 := (Option.some.inj h).symm
    exact ⟨(Fin.val : Fin 7 → ℕ), Eleven.steps, rfl, Eleven.dimensions Eleven.basis.some⟩
  | f12 s hs =>
    obtain rfl : δ = 1 := (Option.some.inj h).symm
    match s with
    | 0 | 1 => omega
    | t+2 => exact ⟨_, Twelve.steps, rfl, Twelve.dimensions t⟩
  | _ => simp [extra, Ne.symm hz] at h

open Moduli in
/-- Corollary 6.4. The largest orbit, its density and the two boundary tests. -/
theorem boundaries (r : Row H) :
    (∃! a : Classes H, lawDim (orbit a) = lawDim (X H)) ∧
    IsOpen (LawSpace.classOf ⁻¹' {r.largestClass}) ∧ IsOpen (Presentation.fiber r.largestClass) ∧
    (Dense ({r.largestClass} : Set (Classes H)) ↔ ¬ Exceptional H) ∧
    (Nonempty (GradeOrder ℕ (Classes H)) ↔ H ≠ [1,3,2] ∧ H ≠ [1,3,4]) ∧
    ((∀ a : Classes H, PureLawBoundary a) ↔ Nonempty (GradeOrder ℕ (Classes H))) ∧
    ((∀ a : Classes H, PureIdealBoundary a) ↔ Nonempty (GradeOrder ℕ (Classes H))) :=
  ⟨r.largest_unique, r.open_orbits.1, r.open_orbits.2, r.largest_dense,
    r.grade_iff.trans not_or, r.pure_boundaries⟩

theorem exceptionalLargest (t : ℕ) :
    (Row.f9tail (t+1) (by omega)).largestClass = Nine.R₂ t := rfl

/-! ## 7. Counting by length -/

open Length HilbertModality.Counts

/-- Theorem 7.1. The last two limits use the count of all admissible functions. -/
theorem counts (k : ℕ) :
    ((fun l ↦ (num l : ℝ) - 5/4 * l) =O[atTop] (fun l ↦ Real.log l)) ∧
    ((fun l ↦ (vertices l : ℝ) - vertexMain l) =O[atTop] (fun l ↦ (l : ℝ))) ∧
    ((fun l ↦ (covers l : ℝ) - coverMain l) =O[atTop] (fun l ↦ (l : ℝ))) ∧
    Tendsto (fun l ↦ (vertices l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/384)) ∧
    Tendsto (fun l ↦ (covers l : ℝ) / (l : ℝ)^3) atTop (𝓝 (1/192)) ∧
    Tendsto (fun l ↦ (vertices l : ℝ) / (num l * (l : ℝ)^2)) atTop (𝓝 (1/480)) ∧
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * num l / denominator l) atTop (𝓝 0) ∧
    Tendsto (fun l : ℕ ↦ (l : ℝ)^k * a l / denominator l) atTop (𝓝 0) := by
  obtain ⟨h₁,h₂,h₃,_,h₅,h₆,h₇⟩ := counting_by_length
  exact ⟨h₁,h₂,h₃,h₅,h₆,h₇,(sparse_modalities k).1,(sparse_modalities k).2.2⟩

#print Length.vertexMain
#print Length.coverMain
#print Length.cutoff
#check Length.exact_components
#check Length.exact_closed
#check Length.presentation_totals

/-- The length-six totals and the first infinite example at length seven. -/
theorem smallLengths :
    functions 6 = admissible 6 ∧ num 6 = 8 ∧ vertices 6 = 25 ∧ covers 6 = 20 ∧
    Nonempty (Classes [1,4,2] ≃ ℂ) ∧ idealDim [1,4,2] (Y [1,4,2]) = natDim 16 := by
  obtain ⟨hf,hn,hv,he⟩ := length_six
  refine ⟨hf,hn,hv,he,offTable (by unfold Admissible; decide) (by unfold FiniteTemplate; decide),?_⟩
  have h := (terminalDuality (n := 4) (d := 2) (q := 2) (r := 8)
    (by decide) le_rfl (by decide) (by decide) (by decide)).1
  rw [show Terminal.profile 4 2 2 = [1,4,2] by decide] at h
  exact h

/-- The eight columns, ordered as in the paper. Each pair counts actual classes and covers. -/
theorem sixTable :
    Length.size [1,1,1,1,1,1] = (1,0) ∧ Length.size [1,2,1,1,1] = (2,1) ∧
    Length.size [1,2,2,1] = (5,5) ∧ Length.size [1,2,3] = (1,0) ∧
    Length.size [1,3,1,1] = (3,2) ∧ Length.size [1,3,2] = (8,9) ∧
    Length.size [1,4,1] = (4,3) ∧ Length.size [1,5] = (1,0) :=
  ⟨entry (Row.f1 1 5 le_rfl (by decide)) (by decide) (by decide),
    entry (Row.f2 2 3 le_rfl (by decide)) (by decide) (by decide),
    entry (Row.f4one 1 le_rfl) (by decide) (by decide),
    entry (Row.f1 2 2 (by decide) (by decide)) (by decide) (by decide),
    entry (Row.f2 3 2 (by decide) (by decide)) (by decide) (by decide),
    entry Row.f9zero rfl (by decide),
    entry (Row.f2 4 1 (by decide) le_rfl) (by decide) (by decide),
    entry (Row.f1 5 1 (by decide) le_rfl) (by decide) (by decide)⟩

section Maxima

open Length.Maxima

/-- The only three lengths without a common maximizer, and the exact costs and gains. -/
theorem maxima (l : ℕ) (hl : 0 < l) :
    ((∃ H, H ∈ maximizers .classes l ∧ H ∈ maximizers .covers l) ↔
      l ≠ 19 ∧ l ≠ 21 ∧ l ≠ 86) ∧
    ((l = 19 ∨ l = 21 ∨ l = 86) → ∀ H ∈ maximizers .classes l, ∀ G ∈ maximizers .covers l,
      Nat.card (Classes H) = Nat.card (Classes G) + 2 ∧
      coverCount (Classes G) = coverCount (Classes H) + if l = 86 then 32 else 2) :=
  ⟨common_iff hl, fun h _ hv _ hb ↦ tradeoff h hv hb⟩

theorem tie88 :
    (maximizers .covers 88).card = 2 ∧
    (functions 88).sup (fun H ↦ coverCount (Classes H)) = 505 :=
  ⟨(count_maximizers .covers 88).trans (by decide), tie.2.2⟩

theorem lateMaxima (l : ℕ) (hl : 89 ≤ l) (k : Kind) :
    maximizers k l = {[1] ++ block 2 ((l+1)/4) ++ block 1 (l-1-2*((l+1)/4))} := by
  ext H
  rw [mem_maximizers, Result.winners, (eventual k l hl).1]
  simp [Family.form, Pattern.expand, widthIndex]

#check winner_iff
#check Length.Maxima.tie

end Maxima

section Orders

open OrderShape

/-- Theorem 7.2. At fixed length, the two counts are complete invariants. -/
theorem orders (r : Row H) (s : Row K) (hl : H.sum = K.sum) :
    Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K :=
  fixed_length r s (.inl hl)

/-- Across lengths, the pair (9,11) separates into two orders, by maximal chain count. -/
theorem ambiguity (r : Row H) :
    (Length.size H ≠ (9,11) → ∀ {K : HF}, Row K →
      (Nonempty (Classes H ≃o Classes K) ↔ Length.size H = Length.size K)) ∧
    (Length.size H = (9,11) ↔ H = OrderShape.short ∨ ∃ s, 4 ≤ s ∧ H = long s) ∧
    chains OrderShape.short = 4 ∧
    ∀ s, 4 ≤ s → chains (long s) = 5 ∧ ¬Nonempty (Classes OrderShape.short ≃o Classes (long s)) :=
  ⟨fun h _ s ↦ pair_iff r s h, OrderShape.exception_iff r, short_counts.2,
    fun s hs ↦ ⟨(long_counts s hs).2, short_ne_long s hs⟩⟩

#check OrderShape.shape_iff
#check OrderShape.exception_counts

theorem orderCount (l : ℕ) (h : 16 ≤ l) :
    Nat.card (Types l) = l + (l+1)/4 + (if l%2 = 0 then 1 else 0) +
      (if l%6 = 2 ∨ l%6 = 4 then 1 else 0) := number_of_orders l h

end Orders

open Inverse

open scoped Classical in
/-- Corollary 7.3. Count functions uniquely determined by length and the two counts. -/
theorem recoverability (l : ℕ) (h : 17 ≤ l) :
    Nat.card (OrderShape.Types l) - (recoverable l).card =
      3 + l%2 + (if IsSquare (8*l+9) then 1 else 0) ∧
    Tendsto (fun i ↦ ((recoverable i).card : ℝ) / num i) atTop (𝓝 1) := by
  refine ⟨?_,recovery_density⟩
  rw [OrderShape.count_types, ← recovery_partition, Nat.add_sub_cancel_left, ambiguous_formula h]
  have := Q_le l
  simp only [← Q_square]
  split <;> omega

#check Inverse.mem_recoverable

/-- Corollary 7.3. The sum with the number of functions of modality exactly one. -/
theorem cancellation (l : ℕ) (h : 31 ≤ l) :
    Nat.card (OrderShape.Types l) + g l = 2*l + 5 + bit (3 ∣ l) :=
  CountReduction.cancellation h

#check CountReduction.at_thirty
#check CountReduction.cancellation_cutoff

/-! ## 7.4. Recognition at the closed orbit -/

/-- Theorem 7.4. Quantify over all subsets of the six data, presentation dimension included. -/
theorem recognition (S : Set Recognition.Datum) :
    Recognition.Determines S ↔
      (.vertices ∈ S ∨ .covers ∈ S) ∧
      ((.length ∈ S ∧ .aut ∈ S) ∨ (.length ∈ S ∧ .law ∈ S) ∨ (.law ∈ S ∧ .aut ∈ S)) :=
  Recognition.determines_iff S

#print Recognition.Datum
#print Recognition.value
#print Recognition.Determines
#check Recognition.point_dimension
#check Recognition.recover_iff

/-- Choosing either count and any two of length, orbit dimension and automorphism
dimension gives six geometric criteria, valid in arbitrary bases. -/
theorem sixCriteria {A B : LocalModel} {ι κ : Type} [Fintype ι] [Fintype κ]
    (hA : HasHilbert A H) (hB : HasHilbert B K)
    (U : Basis ι ℂ A.carrier) (V : Basis κ ℂ B.carrier)
    (h : Finite (Classes H)) (g : Finite (Classes K))
    (ha : ClosedOrbit (Recognition.point hA)) (hb : ClosedOrbit (Recognition.point hB))
    (hc : Nat.card (Classes H) = Nat.card (Classes K) ∨
      coverCount (Classes H) = coverCount (Classes K)) :
    let hl := H.sum = K.sum
    let ho := lawDim (orbit (Recognition.point hA)) = lawDim (orbit (Recognition.point hB))
    let hr := affineDim (Set.range (fullMatrix U U)) = affineDim (Set.range (fullMatrix V V))
    (hl ∧ ho ∨ hl ∧ hr ∨ ho ∧ hr) → H = K := by
  obtain ⟨q, hq⟩ : ∃ q : Length.Maxima.Kind, q.get (Length.size H) = q.get (Length.size K) := by
    rcases hc with hc | hc
    · exact ⟨.classes,hc⟩
    · exact ⟨.covers,hc⟩
  dsimp only
  rintro (⟨hl,ho⟩ | ⟨hl,hr⟩ | ⟨ho,hr⟩)
  · exact Recognition.by_orbits q h g ha hb hl hq ho
  · exact Recognition.by_automorphisms q hA hB U V h g ha hb hl hq hr
  · exact Recognition.by_dimensions q hA hB U V h g ha hb hq ho hr

/-- A version directly on classes, using length, class count and law orbit dimension. -/
theorem byClassCount {x : Classes H} {y : Classes K}
    (h : Finite (Classes H)) (g : Finite (Classes K)) (hx : ClosedOrbit x) (hy : ClosedOrbit y)
    (hl : H.sum = K.sum) (hc : Nat.card (Classes H) = Nat.card (Classes K))
    (ho : lawDim (orbit x) = lawDim (orbit y)) : H = K :=
  Recognition.by_orbits .classes h g hx hy hl hc ho

/-- Omitting both counts loses information even with all four other data. -/
theorem obstruction :
    ∀ H ∈ ({[1,2,2,2], [1,2,2,1,1]} : Set HF), ∃ x : Classes H,
      ClosedOrbit x ∧ H.sum = 7 ∧ orbitDimension x = 26 ∧
      derivations x = 10 ∧ Presentation.fiberDimension x = 2 := by
  have witness {K : HF} (r : Row K) (hl : K.sum = 7)
      (ho : Recognition.rowValue r .law = 26) (hr : Recognition.rowValue r .aut = 10)
      (hp : Recognition.rowValue r .presentation = 2) :
      ∃ x : Classes K, ClosedOrbit x ∧ K.sum = 7 ∧ orbitDimension x = 26 ∧
        derivations x = 10 ∧ Presentation.fiberDimension x = 2 :=
    ⟨r.smallestClass, (r.closed_iff _).mpr rfl, hl, (Recognition.value_eq r .law).trans ho,
      (Recognition.value_eq r .aut).trans hr, (Recognition.value_eq r .presentation).trans hp⟩
  intro H h
  rcases h with h | h
  · rw [h, show [1,2,2,2] = [1,2] ++ block 2 2 by decide]
    exact witness (.f4zero 2 (by decide)) rfl rfl rfl rfl
  · rw [Set.mem_singleton_iff.mp h, show [1,2,2,1,1] = [1,2] ++ block 2 1 ++ block 1 2 by decide]
    exact witness (.f4long 1 2 le_rfl le_rfl) rfl rfl rfl rfl

#check Recognition.Determines.law_or_aut
#check Recognition.Determines.length_or_law
#check Recognition.Determines.length_or_aut

end FiniteHilbert.Orders
