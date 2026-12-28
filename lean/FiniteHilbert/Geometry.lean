import FiniteHilbert.AutomorphismDimension
import FiniteHilbert.BinaryIntegralCriterion
import FiniteHilbert.CompareTails
import FiniteHilbert.MarkIndex
import FiniteHilbert.FiveCalculator
import FiniteHilbert.FiveDiagram
import FiniteHilbert.LongScalarValueForm
import FiniteHilbert.PairedAction
import FiniteHilbert.RationalProfile
import FiniteHilbert.RelationTables
import FiniteHilbert.ScalarCardinality
import FiniteHilbert.ScalarCommonDimension
import FiniteHilbert.ScalarOrderShift
import FiniteHilbert.WorstMark
import FiniteHilbert.LocalDerivations
import FiniteHilbert.Presentations
import FiniteHilbert.BinaryClosed
import FiniteHilbert.UnequalClosed
import FiniteHilbert.QuadraticMaximum
import FiniteHilbert.SharpQuadratic
import FiniteHilbert.SharpFamily
import FiniteHilbert.TerminalDeficit
import FiniteHilbert.AlgebraicBoundary
import FiniteHilbert.ProperSubfield
import FiniteHilbert.LinearCode
import FiniteHilbert.LocalTopCounts
import FiniteHilbert.ExtraParameters
import FiniteHilbert.FiniteFields
import FiniteHilbert.ChainParameters
import FiniteHilbert.AlgebraicDiagram
import FiniteHilbert.UniformPatterns

/-!
# Closed orbits and fields of definition of local Artinian algebras

The section and result numbers refer to the full paper. `Classes H` is the quotient of
local complex algebras by algebra isomorphism. The leading 1 belongs to H. In this order
`b ≤ a` means that a specializes to b, and `Arrow a b` means that b is covered by a.
The law dimension j and presentation dimension p are `orbitDimension` and `fiberDimension`.
All dimensions in this file are over ℂ. The subfield k is the base for parameter counts.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Geometry

variable {H : HF}

section OrbitModels
open Presentation

/-- Lemma 1.1. Arbitrary choices of presentations and radical frames give the same order. -/
theorem orbitModels (J K : Space H) (b c : Locus H)
    (hb : classOf J = ofLaw b) (hc : classOf K = ofLaw c) :
    K ∈ closure {I : Space H | I.J ∈ idealOrbit H J.J} ↔
      c.val ∈ X H ∩ lawClosure (lawOrbit b.val) := by
  rw [ideal_order, hb, hc, ofLaw_le_iff_relative_closure]

/-- Lemma 1.1. Add the derivation dimension on each side to avoid truncated subtraction. -/
theorem orbitDimensions {A : LocalModel} (h : HasHilbert A H) :
    let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A, h⟩
    let r := Module.finrank ℂ (Derivation ℂ A.carrier A.carrier)
    orbitDimension a + r = radicalDim H ^ 2 ∧
      fiberDimension a + r = embDim H * radicalDim H :=
  intrinsic_dimensions h

-- The shift on arbitrary families, existence of saturated chains, and forms in word charts.
#check automorphism_dimension
#check Presentation.dimension
#check Presentation.drop_eq
#check FiniteHilbert.saturated
#check Presentation.form_iff_stable
#check Presentation.form_iff_word_chart
end OrbitModels

section Shifted
open Monomial

/-- Theorem 2.1. The equivalence is realized by the indicated polynomial quotients.
Every class reaches one of them by a finite sequence of covers, possibly empty. -/
theorem closedClasses (h : Admissible H) :
    ∃ e : ShiftedDiagrams H ≃ Closed H,
      (∀ D, Nonempty ((Poly (embDim H) ⧸ ideal D.val) ≃ₐ[ℂ] (e D).val.out.val.carrier)) ∧
      ∀ a : Classes H, ∃ D, Relation.ReflTransGen Arrow a (e D).val := by
  refine ⟨closedEquiv h.wellFormed, realize_quotient h.wellFormed, fun a ↦ ?_⟩
  obtain ⟨b, hb, hab⟩ := closed_below a
  obtain ⟨D, he⟩ := (closedEquiv h.wellFormed).surjective ⟨b, hb⟩
  exact ⟨D, by rw [he]; exact hab⟩

#print Monomial.Diagram
#print Monomial.Shifted
#check Monomial.closed_iff_shifted
#check Monomial.shifted_rigidity
#check Monomial.closed_finite
#check Monomial.binary_closed

-- The two sets from the opening example, with variables numbered from zero.
theorem nets :
    Enumerate.diagrams [1,3,3] =
      ({ {0,{0},{1},{2},{0,2},{1,2},{2,2}},
         {0,{0},{1},{2},{1,1},{1,2},{2,2}} } : Finset (Finset (Monomial.Word 3))) := by
  decide

-- The dimension counts apply even to a monomial quotient that is not closed.
#print Monomial.obstructions
#check Monomial.Diagram.dimension
#check Monomial.Enumerate.classify_quotient
#check Monomial.Enumerate.classify_dim
#check Monomial.unequal_closed

/-- In the same order as the two nets, adding z³ gives p = 2 and 4. -/
theorem extendedNets :
    let D : Finset (Monomial.Word 3) := {0,{0},{1},{2},{0,2},{1,2},{2,2},{2,2,2}}
    let E : Finset (Monomial.Word 3) := {0,{0},{1},{2},{1,1},{1,2},{2,2},{2,2,2}}
    Enumerate.diagrams [1,3,3,1] = {D, E} ∧
      (obstructions D).card = 2 ∧ (obstructions E).card = 4 := by
  exact ⟨by decide, by decide, by decide⟩

open Quadratic in
/-- §2. The closed quadratic classes and their presentation dimensions. The bits are
read from the last insertion back to the first. Reversing the runs preserves the sum. -/
theorem quadratic {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (hu : q ≤ total n) :
    (Nat.card (Closed [1,n,q]) =
      (∏ i ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℕ) ^ (i+1))).coeff q) ∧
    (Nat.card (Closed [1,n,q]) = 1 ↔ min q (total n - q) ≤ 2) ∧
    (∀ p, Nonempty ({v : Bits n // weight v = q ∧ pairsAcross (runs v) = p} ≃
      ClosedAt n q p)) ∧
    (∀ a : Closed [1,n,q], Presentation.fiberDimension a.val ≤ n.choose 2) ∧
    (2 ≤ n → Nat.card (ClosedAt n q (n.choose 2)) =
      if q = n^2/4 ∨ q = (n+1)^2/4 then 1 else 0) := by
  have hw : wellFormed [1,n,q] = true := by simp [wellFormed, hn, hq]
  exact ⟨closed_formula hn hq, closed_one_iff hn hq hu, fun p ↦ ⟨classified hw p⟩,
    layer_upper hw, fun h ↦ largest_count h hq⟩

#check Quadratic.closed_formula
#check Quadratic.weight_sum
#check Quadratic.layer_dimension
#check Quadratic.largest_iff

open Sharp
#print Sharp.Side.size
#print Sharp.Side.cost
#check Sharp.Side.fits_iff
#check Sharp.Side.mem_standard
#check Sharp.mem_sides

/-- Theorem 2.2. Outside the two zero-dimensional cases each successful row contributes
one closed quotient. The row test keeps just the first row in embedding dimension two. -/
theorem sharpDimension (a : Classes H) (hf : ¬ (H = [1] ∨ f1 H = true)) :
    embDim H - 1 ≤ Presentation.fiberDimension a ∧
    (¬ ClosedOrbit a → embDim H ≤ Presentation.fiberDimension a) ∧
    Nat.card (Extremal H) ≤ 2 ∧
    ∃ (hn : 2 ≤ embDim H) (e : ↥(sides H) ≃ Extremal H),
      ∀ s, ClosedOrbit (e s).val ∧
        Nonempty ((Poly (embDim H) ⧸ ideal (s.val.standard hn)) ≃ₐ[ℂ]
          (e s).val.out.val.carrier) := by
  have hw := (rep a).property.1
  obtain ⟨_, _, _, hd, _⟩ := shifted_specialization a
  have hn := (hd.obstruction_bound hw hf).1
  obtain ⟨h, h'⟩ := Presentation.lower_bound a hf
  exact ⟨h, h', (Calculator.at_most_two H).2, hn, Sharp.classification hn hw hf,
    fun s ↦ ⟨Sharp.closed H _, realize_quotient hw (shifted s hn)⟩⟩

#check Presentation.zero_iff
#check Calculator.sharpCount_correct
#check Sharp.quadratic_positive
#check Sharp.quadratic_two
#check Sharp.Terminal.first_iff
#check Sharp.Terminal.last_iff
#check Sharp.Terminal.half_count
end Shifted

open Monomial.Sharp in
/-- §2, final example. Full growth through n−2, then half the space in degree n−1.
The Grassmannian dimension bound proves infinitude directly, without the finite list. -/
theorem halfLayer {n : ℕ} (hn : 3 ≤ n) :
    let q := monomialCount n (n-2)
    let H := Monomial.Sharp.Terminal.half n
    Nat.card (Extremal H) = 2 ∧
    idealDim H (Y H) = natDim (q^2) ∧ n^2 ≤ q^2 ∧
    (∀ a : Classes H, Presentation.fiberDimension a ≤ n^2 - 1) ∧ Infinite (Classes H) := by
  let q := monomialCount n (n-2)
  have hq : n ≤ q := by
    calc
      n = n.choose 1 := by simp
      _ = n.choose (n-1) := Nat.choose_symm_of_eq_add (by omega)
      _ ≤ (n+(n-2)-1).choose (n-1) := Nat.choose_le_choose _ (by omega)
      _ = q := Nat.choose_symm_of_eq_add (by omega)
  have he : q + q = monomialCount n (n-2+1) := by
    have e := Monomial.Sharp.Terminal.central (n-2)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n), two_mul] at e
    exact e.symm
  have hd : 2 ≤ n-2+1 := by omega
  have hs := FiniteHilbert.Terminal.shape (by omega : 0 < n) hd (by omega : 0 < q) he
  have eq : Monomial.Sharp.Terminal.half n = FiniteHilbert.Terminal.profile n (n-2+1) q := by
    simp [Monomial.Sharp.Terminal.half, terminal, FiniteHilbert.Terminal.profile,
      FiniteHilbert.Terminal.lower, List.range_succ_eq_map, fullSequence, monomialCount,
      Function.comp_def, q]
  have hh := Monomial.Sharp.Terminal.half_count hn
  have hsq := Nat.mul_le_mul hq hq
  dsimp only
  refine ⟨hh, ?_⟩
  rw [eq]
  refine ⟨by simpa only [FiniteHilbert.Terminal.last_size, sq] using hs.ideal_dimension,
    by simpa only [sq] using hsq, fun a ↦ ?_, not_finite_iff_infinite.mp fun hf ↦ ?_⟩
  · simpa only [FiniteHilbert.Terminal.emb _ _ hd] using hs.projective_bound a
  have ht := hs.finite_necessary hf
  rw [FiniteHilbert.Terminal.last_size, FiniteHilbert.Terminal.emb _ _ hd, sq] at ht
  exact ht.not_ge hsq

open Parameters Moduli

section Codes

/-- Theorem 3.1. The invariant on radical tables has a constructible graph. Its value
depends only on the unmarked class, separates classes and commutes with every twist. -/
theorem invariant (H : HF) :
    ConstructibleMap (tableCode (radicalDim H)) ∧
    (∀ b : Locus H, tableCode _ (lawCoordinates b.val) = code (ofLaw b)) ∧
    Function.Injective (code (H := H)) ∧
    ∀ (σ : ℂ ≃+* ℂ) (a : Classes H), code (twistOrder σ H a) = σ ∘ code a :=
  ⟨tableCode_graph _, fun b ↦ tableCode_eq (encodes_law b), code_injective, code_twist⟩

#print Parameters.Uses
#print Parameters.count
#check Parameters.count_isLeast
#check Parameters.selected_bound

/-- Theorem 3.1. The dimension excess of a nonempty stratum is exactly the dimension
of its code image. Parameter count zero is countably infinite only for positive excess. -/
theorem stratumParameters (k : Subfield ℂ) [Countable k] {j s : ℕ}
    (hd : lawDim (Xstratum H j) = natDim (j+s)) :
    affineDim (code '' stratum H j) = natDim s ∧
    (∀ r, (∃ a ∈ stratum H j, count k a = r) ↔ r ≤ s) ∧
    (0 < s → Nonempty (level k H j 0 ≃ ℕ)) ∧
    ∀ r, 0 < r → r ≤ s → Nonempty (level k H j r ≃ ℂ) := by
  have h (r : ℕ) : natDim (j+r) ≤ lawDim (Xstratum H j) ↔ r ≤ s := by
    rw [hd, natDim_le_natDim, Nat.add_le_add_iff_left]
  refine ⟨?_, fun r ↦ (stratum_spectrum k H j r).symm.trans (h r),
    fun hs ↦ stratum_algebraic k ((h 1).mpr hs),
    fun r hr hu ↦ Parameters.stratum_continuum k hr ((h r).mpr hu)⟩
  have he := laws_dimension (H := H) (j := j) (S := stratum H j) Set.Subset.rfl
  rw [laws_stratum, hd, natDim_add, add_comm, add_comm (natDim j)] at he
  exact (add_natDim_injective j he).symm

/-- Theorem 3.1. Modality is both the largest parameter count and the unique rank
occupied by a finite nonempty collection of conjugacy orbits. Algebraic extensions
are free. The bound on projection fibres is uniform over the image. -/
theorem parameters (k : Subfield ℂ) [Countable k] (H : HF) (m : ℕ) :
    (∀ a : Classes H, count k a = trSize k (Set.range (code a))) ∧
    (ModalityExactly H m ↔ IsGreatest (Set.range (count (H := H) k)) m) ∧
    (ModalityExactly H m ↔ (orbitsAt k H m).Finite ∧ (orbitsAt k H m).Nonempty) ∧
    (ModalityAtMost H m ↔ ∃ (P : Rows H m) (N : ℕ), ∀ y,
      {a | linearCode H P a = y}.Finite ∧ {a | linearCode H P a = y}.ncard ≤ N) :=
  ⟨fun a ↦ (code_rank k a).symm, exactly_iff k H m, modality_by_orbits H
    (available_countable k m), modality_bounded_iff H m⟩

#check Parameters.code_modality_exact
#check Moduli.laws_dimension
#check Moduli.presentations_dimension
#check Parameters.classOrbit_law
#check Parameters.classOrbit_presentation

open Presentation

/-- The criterion for density after Theorem 3.1 uses the *largest* orbit stratum.
The dimension of lower strata plays no role. The preimage here is a set of ideals. -/
theorem density {d : ℕ} (hi : IsIrreducible (Set.univ : Set (Space H)))
    (hd : familyDimension (Set.univ : Set (Classes H)) = natDim d)
    (k : Subfield ℂ) (a : Classes H) :
    Dense (classOf ⁻¹' classOrbit k a) ↔
      fiberDimension a = maxFiber H ∧ count k a = d - maxFiber H := by
  have hi' : IsIrreducible (Set.univ : Set (Classes H)) := by
    rw [irreducible_iff_prime, laws_univ]
    exact (space_irreducible H).mp hi
  change Dense (classOf ⁻¹' classOrbit k a) ↔ a ∈ topLevel H ∧ _
  rw [← dense_top hi' hd, dense_iff_closure_eq, dense_iff_closure_eq, ← closure_ideals]
  constructor
  · intro h
    exact (classOf_surjective H).preimage_injective (by rw [h, Set.preimage_univ])
  · intro h
    rw [h, Set.preimage_univ]

#check Parameters.dense_unique
#check Moduli.open_ideals
#check Parameters.local_parameters
#check Parameters.local_zero
#check Parameters.local_positive
#check Parameters.local_last
#check Presentation.Normalized.ideal_field
#check Presentation.minimum_count
#check Presentation.stable_open_iff

/-- Every presentation field contains the moduli field. A k-form exists exactly when
a presentation with field k can be chosen in any given open meeting the orbit. -/
theorem idealFields (k : Subfield ℂ) (a : Classes H)
    {U : Set (Space H)} (ho : IsOpen U) (hu : (fiber a ∩ U).Nonempty) :
    (∀ p ∈ fiber a, moduliField k a ≤ idealField k p) ∧
    (Descent.HasForm k a ↔ ∃ p ∈ fiber a ∩ U, idealField k p = k) := by
  have inc (p : Space H) : k ≤ idealField k p := (idealField_le.mp le_rfl).1
  refine ⟨fun p hp ↦ moduliField_le_of_form (inc p)
    (form_of_stable hp (stable_idealField k p)), ?_⟩
  rw [stable_open_iff ho hu]
  constructor
  · rintro ⟨p, hp, hs⟩
    exact ⟨p, hp, le_antisymm (idealField_le.mpr ⟨le_rfl, hs⟩) (inc p)⟩
  rintro ⟨p, hp, he⟩
  exact ⟨p, hp, (idealField_le.mp he.le).2⟩

/-- The rank range of a presentation in an arbitrary open set meeting its orbit. -/
theorem presentationParameters (k : Subfield ℂ) [Countable k] (a : Classes H)
    {U : Set (Space H)} (ho : IsOpen U) (hu : (fiber a ∩ U).Nonempty) (r : ℕ) :
    ((∃ p ∈ fiber a ∩ U, idealRank k p = r) ↔
      count k a ≤ r ∧ r ≤ count k a + fiberDimension a) ∧
    (count k a < r → r ≤ count k a + fiberDimension a →
      Nonempty (↥{p ∈ fiber a ∩ U | idealRank k p = r} ≃ ℂ)) :=
  ⟨(local_ranks k ho hu r).trans (and_iff_left (available_countable k r)),
    fun hl hh ↦ many_at_rank ho hu hl hh (available_countable k r)⟩
end Codes

section Infinite

/-- Corollary 3.2. One finite extension works on the entire common boundary.
Every maximal member receives an arrow from every selected one-parameter class. -/
theorem infiniteDiagrams (k : Subfield ℂ) [Countable k] (H : HF) [Infinite (Classes H)] :
    (∀ L : Subfield ℂ, L ≠ ⊤ → Nonempty ({a : Classes H // ¬ Descent.HasForm L a} ≃ ℂ)) ∧
    Nonempty (Classes H ≃ ℂ) ∧ Nonempty (Edges (Classes H) ≃ ℂ) ∧
    ∃ (j : ℕ) (L : IntermediateField k ℂ) (S U : Set (Classes H)),
      FiniteDimensional k L ∧ Nonempty (S ≃ ℂ) ∧ S ⊆ level k H j 1 ∧
      IsAntichain (· ≤ ·) S ∧ U.Finite ∧ U.Nonempty ∧
      (∀ x ∈ U, Descent.HasForm L x) ∧ (∀ a ∈ S, Set.Iio a = U) ∧
      ∀ b, Maximal (· ∈ U) b → (∀ a ∈ S, Arrow a b) ∧ Nonempty (Sources b ≃ ℂ) := by
  obtain ⟨j, L, S, U, b, hL, he, hs, ha, hf, hb, hu, hl⟩ := Parameters.common_lower k H
  refine ⟨fun _ h ↦ Descent.proper_continuum h H, infinite_classes_continuum inferInstance,
    edge_continuum H, j, L, S, U, hL, he, hs, ha, hf, ⟨b, hb⟩, hu,
    fun a h ↦ (hl a h).1, fun c hc ↦ ?_⟩
  have covers (a) (h : a ∈ S) : Arrow a c := by
    have eq := (hl a h).1
    refine ⟨show c ∈ Set.Iio a by rw [eq]; exact hc.1, fun d hcd hda ↦ ?_⟩
    exact hcd.not_ge (hc.2 (by rwa [← eq]) hcd.le)
  exact ⟨covers, continuum_of_subset (S := {a | Arrow a c}) covers he⟩

#check Descent.nonreal_continuum
#check Moduli.infinite_arrows

/-- The comparison after Corollary 3.2 uses the finite integral tables from paper I. -/
theorem allForms (H : HF) {L : Subfield ℂ} (hl : L ≠ ⊤) :
    (Finite (Classes H) ↔ ∀ a : Classes H, Descent.HasForm ℤ a) ∧
    (Finite (Classes H) ↔ ∀ a : Classes H, Descent.HasForm L a) :=
  ⟨Descent.finite_iff_forms ℤ H, Descent.finite_iff_proper hl H⟩

#check Uniform.constructible_closure
#print Moduli.ConstructibleRel

open scoped ENat in
/-- Theorem 3.3. The pair is ordered as (incoming, outgoing), with ⊤ for infinity.
Constructibility of a relation is tested on pairs of radical tables. -/
theorem valencies (H : HF) :
    ConstructibleRel (fun a b : Classes H ↦ b ≤ a) ∧
    ConstructibleRel (Arrow (P := Classes H)) ∧
    (Set.range (Moduli.valencies (H := H))).Finite ∧
    (∀ p : ℕ∞ × ℕ∞, Constructible {a : Classes H | Moduli.valencies a = p}) ∧
    ∀ a : Classes H, (Infinite (Sources a) → Nonempty (Sources a ≃ ℂ)) ∧
      (Infinite (Targets a) → Nonempty (Targets a ≃ ℂ)) :=
  ⟨specialization_graph H, hasse_graph H, finite_valencies H, valency_locus H,
    fun a ↦ ⟨fun _ ↦ sources_continuum a, fun _ ↦ targets_continuum a⟩⟩
end Infinite

section Fields

/-- Corollary 3.4. The fixed field, a bounded finite extension carrying a model and
the least algebraically closed field of definition. The bound depends only on D. -/
theorem fields (k : Subfield ℂ) (a : Classes H) :
    (∀ z : ℂ, z ∈ moduliField k a ↔
      ∀ σ, Fixes k ∅ σ → twistOrder σ H a = a → σ z = z) ∧
    (∃ E : IntermediateField (moduliField k a) ℂ, FiniteDimensional (moduliField k a) E ∧
      Descent.HasForm E a ∧ Module.finrank (moduliField k a) E ≤
        (lawSection (radicalDim H)).bound) ∧
    classField k a = fieldOf (moduliField k a) ∅ ∧
    IsLeast {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a} (classField k a) :=
  ⟨fun _ ↦ mem_moduliField, bounded_descent k a, classField_moduliField k a,
    classField_isLeast k a⟩

#print Parameters.moduliField
#check Parameters.jointRank_isLeast

/-- Corollary 3.4. The chain is read from source f m to target f 0. The first bound
concerns the joint cost of all vertices over the source's closed field. -/
theorem chains (k : Subfield ℂ) (f : ℕ → Classes H) (m : ℕ)
    (h : ∀ i < m, f i < f (i+1)) :
    jointRank (classField k (f m)) f (Set.Iic m) + orbitDimension (f 0) + m ≤
      orbitDimension (f m) ∧
    count k (f 0) + orbitDimension (f 0) + m ≤ count k (f m) + orbitDimension (f m) :=
  ⟨chain_relative_bound k f m h, tableMax_chain k f m h⟩

#check Parameters.field_of_drop_one

/-- Corollary 3.4. Both tests quantify over immediate neighbours only. -/
theorem neighboursOver (k : Subfield ℂ) [Countable k] (a : Classes H) :
    (Finite (Targets a) ↔ ∀ b, Arrow a b → classField k b ≤ classField k a) ∧
    (Finite (Sources a) ↔ ∀ b, Arrow b a → classField k b ≤ classField k a) :=
  ⟨Parameters.finite_targets_iff k a, Parameters.finite_sources_iff k a⟩

/-- Corollary 3.4. Elementarity uses order, covers and orbit-dimension predicates.
For each tuple length a single extension suffices, even with ambient valencies fixed. -/
theorem elementary (k : Subfield ℂ) [Countable k] (H : HF) (m : ℕ) :
    Countable (Diagrams.algebraic k H) ∧ (Diagrams.algebraic k H).IsElementary ∧
    (∀ a : Classes H, a ∈ Diagrams.algebraic k H ↔ Descent.HasForm (fieldOf k ∅) a) ∧
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧
      ∀ x : Fin m → Classes H, ∃ y : Fin m → Classes H, ∀ i,
        Descent.HasForm L (y i) ∧ orbitDimension (y i) = orbitDimension (x i) ∧
        Moduli.valencies (y i) = Moduli.valencies (x i) ∧
        ∀ j, (y i ≤ y j ↔ x i ≤ x j) ∧ (Arrow (y i) (y j) ↔ Arrow (x i) (x j)) := by
  obtain ⟨_, L, _, _, hL, hs, hp⟩ := Diagrams.uniform_patterns k (Fin m)
    (Set.finite_empty (α := Classes H)) (fun _ h ↦ h.elim)
  refine ⟨Diagrams.algebraic_countable k H, Diagrams.elementary k H,
    Diagrams.mem_algebraic k, L, hL, fun x ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := hp x
  refine ⟨y, fun i ↦ ?_⟩
  have h := (Diagrams.code_eq_iff _ _).mp he (.inl i)
  exact ⟨(hs _ (hy i)).2, h.1, h.2.1, fun j ↦ h.2.2 (.inl j)⟩
end Fields

end FiniteHilbert.Geometry
end

noncomputable section
namespace FiniteHilbert.Geometry
open HilbertModality
open scoped Classical ENat
open Descent Parameters Presentation Moduli BinaryForms

/-! ## 4. Long binary tails

The first defect is in degree d, the final nonzero layer is e, and the polynomial degree
bound is n = d − 2. Natural-number subtraction incorporates the maximum with zero.
A root list includes repetitions. A nonconstant list has at least two distinct entries.
In the specialization order, b ⋖ a is the downward arrow from a to b. -/
section
open LongScalar
variable {d e n : ℕ}

#print LongScalar.hilbert
#print LongScalar.Affine

/-- Theorem 4.1, polynomial representatives, equivalence and modality. -/
theorem scalarClassification (hd : 2 ≤ d) (he : d < e) :
    (∀ a : Classes (hilbert d e), ∃ p : Polynomial ℂ,
      p.natDegree ≤ d - 2 ∧ atPolynomial hd he.le p = a) ∧
    (∀ p q : Polynomial ℂ, p.natDegree ≤ d - 2 → q.natDegree ≤ d - 2 →
      (atPolynomial hd he.le p = atPolynomial hd he.le q ↔ LongScalar.Affine p q)) ∧
    ModalityExactly (hilbert d e) (d - 4) :=
  ⟨represented hd he.le, fun _ _ ↦ atPolynomial_eq hd he, LongScalar.modality hd he⟩

#check LongScalar.adapt
#check LongScalar.Adapted.present
#check LongScalar.read_polynomial
#check LongScalar.at_encode
#print Dense.canonical
#print Weights.pivot
#check LongScalar.strata
#check LongScalar.mono_polynomial
#print LongScalar.exponents

/-- Theorem 4.1, all four possible kinds of source, including the zero polynomial. -/
theorem scalarCovers (hd : 2 ≤ d) (he : d < e) (b : Classes (hilbert d e)) :
    (¬ b ⋖ origin hd he.le) ∧
    (b ⋖ monoClass hd he.le 0 ↔ b = origin hd he.le) ∧
    (∀ j, 0 < j → j ≤ d - 2 → (b ⋖ monoClass hd he.le j ↔ b = monoClass hd he.le 0)) ∧
    (∀ r (u : Vec r), r ≤ d - 2 → ¬ Constant u →
      (b ⋖ LongScalar.algebra hd he.le u ↔ ∃ j ∈ exponents u, b = monoClass hd he.le j)) :=
  ⟨no_cover_to_origin hd he, covers_constant hd he, fun _ hj hu ↦ covers_mono hd he hu hj,
    fun _ _ hr hu ↦ LongScalar.covers hd he hr hu⟩

/-- Theorem 4.1, presentation orbit dimensions. -/
theorem scalarDimensions (hd : 2 ≤ d) (he : d < e) :
    fiberDimension (origin hd he.le) = e - d + 1 ∧
    fiberDimension (monoClass hd he.le 0) = e - d + 1 + 1 ∧
    (∀ j, 0 < j → j ≤ d - 2 → fiberDimension (monoClass hd he.le j) = e - d + 1 + 2) ∧
    (∀ r (u : Vec r), r ≤ d - 2 → ¬ Constant u →
      fiberDimension (LongScalar.algebra hd he.le u) = e - d + 1 + 3) :=
  ⟨dim_zero hd he, dim_constant hd he, fun _ ↦ dim_mono hd he, fun _ _ ↦ dim_many hd he⟩

/-- Theorem 4.1, one positive label. The first valency counts incoming arrows. -/
theorem scalarIncoming (hd : 2 ≤ d) (he : d < e) (hn : 2 ≤ d - 2)
    {j : ℕ} (hp : 0 < j) (hj : j ≤ d - 2) :
    affineDim (code '' {a | Arrow a (monoClass hd he.le j)}) = natDim (max (j-2) (d-2-j-1)) ∧
    Moduli.valencies (monoClass hd he.le j) =
      (if d-2 = 2 then 1 else if d-2 = 3 ∧ j = 2 then 2 else ⊤, 1) ∧
    (0 < max (j-2) (d-2-j-1) → Nonempty (Sources (monoClass hd he.le j) ≃ ℂ)) := by
  refine ⟨source_dimension hd he hn hp hj, ?_, continuum_sources hd he hp hj⟩
  rw [valencies_mono hd he hp hj, if_neg (by omega : d - 2 ≠ 1)]

open LongScalar.Common
#print LongScalar.Common.Possible
#print LongScalar.Common.limit
#print LongScalar.Common.candidates
#print LongScalar.Common.maxRoots

/-- Theorem 4.1, arbitrary nonempty J. The candidates are the feasible members of
{n, max J}. Each contributes one source in the finite case. -/
theorem scalarSources (he : n + 2 < e) {J : Finset ℕ}
    (hv : LongScalar.Common.Labels n J) (hne : J.Nonempty) :
    (∀ x, x ∈ family he J ↔ ∀ j ∈ J, Arrow x (monoClass (Marked.lower n) he.le j)) ∧
    ((family he J).Nonempty ↔ (candidates n J).Nonempty) ∧
    ((candidates n J).Nonempty →
      affineDim (code '' family he J) = natDim (maxRoots n J - 2)) ∧
    (maxRoots n J ≤ 2 → (family he J).encard = ↑(candidates n J).card) ∧
    (3 ≤ maxRoots n J → Nonempty (↥(family he J) ≃ ℂ)) := by
  refine ⟨fun _ ↦ family_iff he hv hne, family_nonempty he hv,
    LongScalar.Common.dimension he hv, ?_, ?_⟩
  · intro h
    rw [full_size he hv, if_pos h]
  · intro h
    have hl := large_family he ⊤ hv h
    rw [top_vertices he, Set.inter_univ] at hl
    exact hl.map fun f ↦ f.trans (Equiv.Set.univ ℂ)

/-- The normalized coefficients determine the class and all its fields of
definition. Every class descends to each relative field of moduli. -/
theorem scalarDescent (hd : 2 ≤ d) (he : d < e) (a : Classes (hilbert d e)) :
    Function.Injective (coordinates hd he) ∧
    (∀ σ, coordinates hd he (twistOrder σ _ a) = σ ∘ coordinates hd he a) ∧
    ∀ k : Subfield ℂ,
      moduliField k a = (IntermediateField.adjoin k (Set.range (coordinates hd he a))).toSubfield ∧
      (HasForm k a ↔ ∀ i, coordinates hd he a i ∈ k) ∧
      HasForm (moduliField k a) a :=
  ⟨coordinates_injective hd he, fun σ ↦ twist_coordinates hd he σ a,
    fun k ↦ ⟨moduli_coordinates hd he k a, coordinate_form hd he k a,
      LongScalar.descends hd he k a⟩⟩

#check LongScalar.coordinate_spec
#check LongScalar.canonical_class
#check LongScalar.standard_iff
#check LongScalar.universal_polynomial
#check LongScalar.Exact.pair_nonzero
#check LongScalar.Exact.pair_one
#check LongScalar.Exact.triple_one
#print LongScalar.Exact.Allowed
#check LongScalar.Exact.factors_label
#check LongScalar.Exact.factors_cell

open scoped Cardinal in
/-- Section 4, permutations of powers and independent bijections within the exact
lower sets, followed by the number of order automorphisms over the complex numbers. -/
theorem scalarSymmetries (he : n + 2 < e) (k : Subfield ℂ) :
    Nonempty ((Projection.vertices k n e ≃o Projection.vertices k n e) ≃
      Exact.Choices n × Exact.Fibres he he k k) ∧
    #(Marked.Space n e ≃o Marked.Space n e) =
      if n ≤ 1 then 1 else if n = 2 then 2 else 2 ^ Cardinal.lift.{1} #ℂ :=
  ⟨⟨Exact.factors he he k k⟩, Exact.full_cardinality he he⟩

#print LongScalar.Five.parameter
#print LongScalar.Five.form
#print LongScalar.Five.linear
#print LongScalar.Five.constant
#print LongScalar.Five.Label.lower

/-- Example after Theorem 4.1. The projective parameter uses none at infinity. -/
theorem scalarCubics (he : 5 < e) :
    (∀ p q : ℂ, p ≠ 0 ∨ q ≠ 0 →
      LongScalar.Affine (Five.cubic p q) (Five.form (Five.parameter p q))) ∧
    Function.Bijective (Five.Label.point he) ∧
    ∀ u v, Arrow (Five.Label.point he u) (Five.Label.point he v) ↔ v ∈ u.lower :=
  ⟨fun _ _ ↦ Five.normal_form, (Five.diagram he).bijective, Five.arrows he⟩
end

/-! ## 5. Terminal binary forms

A Diagram contains an onto map from d-tuples in an affine chart, the exact criterion
for two tuples to define the same class, the order and cover tests, maximality,
presentation dimensions and the length of every maximal chain. The two instances
below have identical root labels. Results stated for D apply to each of them. -/
section
variable {d n e : ℕ} {H : HF} {k L : Subfield ℂ}

#print BinaryForms.Overlap
#check BinaryForms.relations_eq
#check BinaryForms.relationDiagram
#check BinaryForms.outputDiagram

/-- Theorem 5.1(i), the two realizations of each divisor and their common invariants. -/
theorem binaryDiagrams (hd : 2 ≤ d) (k : Subfield ℂ) :
    ModalityExactly (relations d) (d - 3) ∧ ModalityExactly (outputs d) (d - 3) ∧
    Marked.Equivariant (relationDiagram hd) ∧ Marked.Equivariant (outputDiagram hd) ∧
    ∀ u : Vec d, (outputDiagram hd).map u = (duality hd).dual ((relationDiagram hd).map u) ∧
      moduliField k ((outputDiagram hd).map u) = moduliField k ((relationDiagram hd).map u) :=
  ⟨BinaryForms.modality hd, (both_modalities hd).2, Marked.relation_equivariant hd,
    Marked.output_equivariant hd, fun u ↦ ⟨output_vertex hd u, BinaryForms.moduli_eq hd k _⟩⟩

/-- Theorem 5.1(i), valid for both diagrams. Every class has a root list. Reordering
and applying a projectivity gives exactly the same class. The arrow test is exhaustive. -/
theorem binaryDiagramLaws (D : BinaryForms.Diagram H d) :
    Function.Surjective D.map ∧
    (∀ u v, D.map u = D.map v ↔ ∃ σ : Equiv.Perm (Fin d), v ∘ σ ∈ images u) ∧
    (∀ u v, Arrow (D.map u) (D.map v) ↔
      (distinct u = 2 ∧ distinct v = 1) ∨
      (3 ≤ distinct u ∧ distinct v = 2 ∧ Overlap u v)) ∧
    (∀ u, fiberDimension (D.map u) = min 3 (distinct u)) ∧
    ∀ s : Flag (Classes H), (s : Set (Classes H)).ncard = min 3 d :=
  ⟨D.onto, D.same, D.arrow, D.dim, D.chains⟩

/-- Theorem 5.1(i), the pure power and the two-point classes indexed by their smaller mass. -/
theorem binaryCovers (hd : 2 ≤ d) (D : BinaryForms.Diagram H d) (u : Vec d) :
    (Arrow (D.map u) D.one ↔ distinct u = 2) ∧
    ∀ j, Valid d j → (Arrow (D.map u) (D.twoPoint j) ↔
      3 ≤ distinct u ∧ ∃ i, mult u i = j ∨ mult u i = d - j) :=
  ⟨D.arrow_one (by omega) u, fun _ hj ↦ D.arrow_two hj u⟩

open BinaryForms.Common
#print BinaryForms.Common.demand
#print BinaryForms.Common.capacity

/-- Theorem 5.1(ii), all three cardinalities and the dimension in class coordinates. -/
theorem binarySources {D : BinaryForms.Diagram H d} (hD : Marked.Equivariant D)
    {J : Finset ℕ} (hv : BinaryForms.Common.Labels d J) (hne : J.Nonempty) :
    (∀ x, x ∈ sources D J ↔ ∀ j ∈ J, Arrow x (D.twoPoint j)) ∧
    ((sources D J).Nonempty ↔ demand J ≤ d ∧ 3 ≤ capacity d J) ∧
    (sources D J).encard =
      (if demand J ≤ d ∧ 3 ≤ capacity d J then if capacity d J = 3 then 1 else ⊤ else 0) ∧
    (demand J ≤ d → 3 ≤ capacity d J →
      affineDim (code '' sources D J) = natDim (capacity d J - 3)) ∧
    (demand J ≤ d → 4 ≤ capacity d J → Nonempty (↥(sources D J) ≃ ℂ)) :=
  ⟨fun _ ↦ BinaryForms.Common.arrows_iff D hv hne, BinaryForms.Common.nonempty D hv,
    size_full D hv, BinaryForms.Common.dimension hD hv, large_full D hv⟩

/-- Theorem 5.1(iii), coefficients over L, allowing nonsplit inputs. -/
theorem binaryFields (hd : 2 ≤ d) (L : Subfield ℂ) :
    (∀ a : Classes (relations d), HasForm L a ↔
      ∃ t : ℕ → L, atRelation hd (L.subtype ∘ t) = a) ∧
    (∀ b : Classes (outputs d), HasForm L b ↔
      ∃ t : ℕ → L, atOutput hd (L.subtype ∘ t) = b) ∧
    ∀ a : Classes (relations d), HasForm L ((duality hd).dual a) ↔ HasForm L a :=
  ⟨relation_form_iff hd L, output_form_iff hd L, (duality hd).dual_form_iff L⟩

#check BinaryForms.integral_reports
#check BinaryForms.relation_vertices
#check BinaryForms.output_vertices

/-- Theorem 5.1(iii), in particular for the two sets of L-forms given just above. -/
theorem binarySubdiagram (hd : 2 ≤ d) {D : BinaryForms.Diagram H d} {S : Set (Classes H)}
    (h : FieldVertices D L S) :
    (subdiagram S).IsElementary ∧
    (∀ x y : S, Arrow x y ↔ Arrow x.val y.val) ∧
    (∀ u : Vec d, distinct u ≤ 3 → S ∩ D.profileSet u = {D.map u}) ∧
    (∀ u : Vec d, 4 ≤ distinct u → Nonempty (↥(S ∩ D.profileSet u) ≃ L)) ∧
    Nonempty (S ≃o D.split L) := by
  have hp : 0 < d := by omega
  obtain ⟨f, _⟩ := h.isomorphic h.onlySplit hp (Equiv.refl _)
  exact ⟨D.elementary hp h.split, D.induced_arrow hp h.split, fun _ ↦ h.singleton,
    fun _ ↦ D.profile_card h.split h.algebraic, ⟨f⟩⟩

/-- Theorem 5.1(iii), uniform in the choice of relation or output on either side. -/
theorem binaryOrders {G : HF} {D : BinaryForms.Diagram H d} {E : BinaryForms.Diagram G e}
    {S : Set (Classes H)} {T : Set (Classes G)}
    (h : FieldVertices D k S) (g : FieldVertices E L T) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Nonempty (S ≃o T) ↔ d = e ∧ (d ≤ 3 ∨ Nonempty (k ≃ L)) :=
  BinaryForms.Common.classification h g hd he

#check BinaryForms.Common.model_orders
#check BinaryForms.Common.cross_classification

open BinaryForms.Marked
#check Marked.same_vector
#check Marked.image_iff
#check Marked.heavyIso

/-- Theorem 5.1(iv), sharp bounds for surjectivity and order embedding.
Both conclusions about fields concern the nonzero part of the affine diagram. -/
theorem forgetMark (hd : 2 ≤ d) (he : n + 2 < e) (hn : n < d) (k L : Subfield ℂ) :
    (∀ (G : HF) (D : BinaryForms.Diagram G d),
      (Function.Surjective (Marked.forget D he hn) ↔ n + 1 = d) ∧
      ((∀ x y, Marked.forget D he hn x ≤ Marked.forget D he hn y ↔ x ≤ y) ↔ 2*n ≤ d) ∧
      (Equivariant D → 2*n ≤ d → ∀ x : Punctured he,
        moduliField k x.val = moduliField k (Marked.forget D he hn x))) ∧
    (2*n ≤ d → ∀ x : Punctured he,
      (HasForm L x.val ↔ HasForm L (Marked.forget (relationDiagram hd) he hn x)) ∧
      (HasForm L x.val ↔ HasForm L (Marked.forget (outputDiagram hd) he hn x))) := by
  refine ⟨fun _ D ↦ ⟨Marked.surjective_iff D he hn, ⟨?_, heavy_le D he hn⟩,
    heavy_forget_moduli D he hn k⟩, heavy_forms he hn L hd⟩
  intro h
  apply (Marked.injective_iff D he hn).mp
  intro x y hxy
  exact le_antisymm ((h x y).mp hxy.le) ((h y x).mp hxy.ge)

open LongScalar.Projection

/-- Theorem 5.1(iv), including zero, with arbitrary last degrees. -/
theorem scalarOrders {m f : ℕ} (he : n + 2 < e) (hf : m + 2 < f) (k L : Subfield ℂ) :
    (subdiagram (vertices k n e)).IsElementary ∧
    (∀ x y : vertices k n e, Arrow x y ↔ Arrow x.val y.val) ∧
    (Nonempty (vertices k n e ≃o vertices L m f) ↔ n = m ∧ (n ≤ 2 ∨ Nonempty (k ≃ L))) :=
  ⟨LongScalar.Projection.elementary he k, induced_arrow he k,
    LongScalar.Projection.classification he hf k L⟩

#check LongScalar.Projection.degree
#check LongScalar.Projection.bottom_map
#check LongScalar.Exact.shifts
#check LongScalar.Exact.full_dimensions
end

/-! ## 6. Fields of definition of binary divisors

The two diagrams have the same field of moduli by binaryDiagrams.
A mark records the canonical coefficient vector after sending a support
point to infinity. The coordinate index i may be repeated in the divisor. -/
section
open Moments
variable {d t : ℕ} {u : Vec d} {hd : 2 ≤ d} {k L : Subfield ℂ}

#print BinaryForms.profileBound
#print BinaryForms.weightSizes
#check BinaryForms.mem_weightSizes
#check BinaryForms.moduli_le_coefficients

/-- Proposition 6.1. An actual minimum among degrees of fields of marked vectors. -/
theorem markingDegree (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (hK : L ≤ coefficientField k u) :
    IsLeast (Set.range fun i ↦
      Module.finrank L (IntermediateField.adjoin L (Set.range (Marked.vector u i))))
      (BinaryForms.markingDegree L u) ∧
    BinaryForms.markingDegree L u ≤ profileBound u ∧
    (distinct u ≤ 4 → BinaryForms.markingDegree L u = 1) ∧
    (IndependentSupport k u → BinaryForms.markingDegree L u = profileBound u) := by
  refine ⟨?_, markingDegree_bound hL, four_mark hL, fun hi ↦ hi.attains hL hK⟩
  obtain ⟨t, ht, _⟩ := first_table hd u
  have hh (i : Fin d) :
      Module.finrank L (IntermediateField.adjoin L (Set.range (Marked.vector u i))) =
        (minpoly L (Moments.sample u t i)).natDegree := by
    rw [← marked_adjoin ht.1 hL, IntermediateField.adjoin.finrank (sample_integral hL t i)]
  obtain ⟨i, hi⟩ := markingDegree_eq hL ht.1
  refine ⟨⟨i, (hh i).trans hi.symm⟩, ?_⟩
  rintro _ ⟨j, rfl⟩
  exact (markingDegree_le hL ht.1 j).trans_eq (hh j).symm

local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

/-- Proposition 6.1. Every profile is attained on a monic rational input. -/
theorem rationalMarking (hd : 2 ≤ d) (u : Vec d) :
    ∃ (v : Vec d) (b : ℕ → ℚ), SameBlocks u v ∧ Rat.castHom ℂ ∘ b = splitParameters v ∧
      moduliField ℚ₀ ((relationDiagram hd).map v) = ℚ₀ ∧ coefficientField ℚ₀ v = ℚ₀ ∧
      BinaryForms.markingDegree ℚ₀ v = profileBound u := by
  obtain ⟨v, b, hv, h, hb, _, _, _, _, he, _⟩ := rational_profile hd u
  exact ⟨v, b, hv, hb, h.moduli hd, h.coefficients, he⟩

#check Moments.signal_exact
#check Moments.signal_iff
#check Moments.polynomial_packet
#check Moments.value_packet
#check Moments.monic_model
#check Moments.Represents.inv
#check Moments.Represents.canonical
#check Moments.Represents.maximizes
#check Moments.Represents.separates
#check Moments.ModelTable.complete

/-- The first separating evaluation, the invariant, its equation and the recovery of
each mark. Here Y is the coefficient table, including the coefficients of Q. -/
theorem markEquation (hd : 2 ≤ d) (k : Subfield ℂ) (u : Vec d) :
    ∃ t ≤ d.choose 2 * (d - 1), First u t ∧
      Maximizes (fun a ↦ distinct (Moments.sample u a)) (d.choose 2 * (d - 1))
        (t, (signals u).card) ∧
      let Y := packet u t
      let A := (relationDiagram hd).map u
      let C := (outputDiagram hd).map u
      let M := moduliField k A
      M = (IntermediateField.adjoin k (Moments.entries Y)).toSubfield ∧
      (polynomial Y).Monic ∧ (polynomial Y).Separable ∧
      Set.BijOn (readVector d Y) {z | Moments.value Y z = 0} (markings hd A) ∧
      (∀ z, Moments.value Y z = 0 →
        let E := IntermediateField.adjoin M {z}
        E = IntermediateField.adjoin M (Set.range (readVector d Y z)) ∧
        FiniteDimensional M E ∧ Module.finrank M E ≤ height Y ∧ HasForm E A ∧ HasForm E C) ∧
      (∏ j ∈ Finset.range d, levelPoly u t (j+1)) = polynomial Y ∧
      ∀ m, (levelPoly u t m).natDegree = (Marked.vectors u (· = m)).card := by
  obtain ⟨t, ht, h⟩ := first_table hd u
  obtain ⟨b, hb, he⟩ := full_sample u
  have htb : t ≤ b := le_of_not_gt fun hl ↦ ht.2 _ hl ((sample_eq u b).mp he)
  have hu := (htb.trans hb).trans (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (distinct_le u)))
  obtain ⟨_, hm, hs, _⟩ := h.equation k
  have hfirst (a : ℕ) (ha : a < t) : distinct (Moments.sample u a) < (signals u).card :=
    lt_of_le_of_ne (sample_bound u a) fun eq ↦ ht.2 a ha ((sample_eq u a).mp eq)
  refine ⟨t, hu, ht, ⟨hu, (sample_eq u t).mpr ht.1, fun a _ ↦ sample_bound u a, hfirst⟩,
    h.relation.moduli k, hm, hs, h.bijective,
    fun _ hz ↦ ⟨(h.primitive k hz).2, h.extension k hz⟩, ?_, level_degree ht.1⟩
  rw [polynomial_packet, level_product ht.1]

#check Moments.peel_spec
#check Moments.markedOver_full
#check Moments.marked_factor_orbits
#check Moments.marked_degree
#check Moments.marked_realization

open Polynomial in
/-- An odd-degree divisor of Q need not be irreducible. One root of that divisor
has odd field degree, which is the hypothesis of the orbit argument. -/
theorem oddFactorRoot (q : Polynomial L) (ho : Odd q.natDegree) :
    ∃ z : ℂ, aeval z q = 0 ∧ Odd (minpoly L z).natDegree := by
  induction q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at ho
  | h₂ q h => rw [natDegree_eq_zero_of_isUnit h] at ho; simp at ho
  | h₃ q p hq hp ih =>
    rw [natDegree_mul hp.ne_zero hq, Nat.odd_add] at ho
    by_cases h : Even q.natDegree
    · obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z p = 0 :=
        IsAlgClosed.exists_aeval_eq_zero _ p (degree_pos_of_irreducible hp.irreducible).ne'
      refine ⟨z, by rw [map_mul, hz, zero_mul], ?_⟩
      rw [← minpoly.eq_of_irreducible hp.irreducible hz,
        natDegree_mul hp.ne_zero (by simpa using hp.ne_zero), natDegree_C, add_zero]
      exact ho.mpr h
    obtain ⟨z, hz, hodd⟩ := ih (Nat.not_even_iff_odd.mp h)
    exact ⟨z, by rw [map_mul, hz, mul_zero], hodd⟩

/-- Theorem 6.2. No upper bound on L. The quadratic extension is common
to the two algebras. The last two criteria count support points and marks. -/
theorem unmarkedDescent (hL : moduliField k ((relationDiagram hd).map u) ≤ L)
    (ht : Separates u t) :
    (∃ E : IntermediateField L ℂ, FiniteDimensional L E ∧ Module.finrank L E ≤ 2 ∧
      HasForm E ((relationDiagram hd).map u) ∧ HasForm E ((outputDiagram hd).map u)) ∧
    (((∃ q : Polynomial L, q ∣ markedOver hL t (fun _ ↦ True) ∧ Odd q.natDegree) ∨
      Odd d ∨ Odd (distinct u) ∨ (∃ m, Odd (weightCount u m)) ∨
      (∃ m, Odd (Marked.vectors u (· = m)).card)) →
      HasForm L ((relationDiagram hd).map u) ∧ HasForm L ((outputDiagram hd).map u)) := by
  refine ⟨Ordered.quadratic hL, ?_⟩
  rintro (⟨q, hq, ho⟩ | ho | ho | ⟨m, ho⟩ | ⟨m, ho⟩)
  · obtain ⟨z, hz, hodd⟩ := oddFactorRoot q ho
    obtain ⟨i, _, rfl⟩ := (markedOver_zero hL).mp
      (Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hq hz)
    exact Ordered.odd_factor hL ht hodd
  · exact Ordered.odd_degree hL ho
  · exact Ordered.odd_support hL ho
  · exact Ordered.odd_marks (P := (· = m)) hL ho
  · exact Ordered.odd_vectors (P := (· = m)) hL ho
end

section
open Moments
variable {d : ℕ} {u : Vec d} {k : Subfield ℂ}

#check Ordered.all_descend_iff

/-- Corollary 6.3. Restricting to countable bases still detects every obstruction. -/
theorem sharpDescent (hd : 2 ≤ d) (u : Vec d) :
    (∀ v, SameProfile u v → ∀ k : Subfield ℂ, Countable k →
      let M := moduliField k ((relationDiagram hd).map v)
      HasForm M ((relationDiagram hd).map v) ∧ HasForm M ((outputDiagram hd).map v)) ↔
    distinct u ≤ 4 ∨ ∃ m, Odd (weightCount u m) := by
  refine ⟨fun h ↦ ?_, fun h v hv k _ ↦ (Ordered.all_descend_iff hd u).mpr h v hv k⟩
  letI : Countable ↥(⊥ : Subfield ℂ) := prime_countable
  obtain ⟨w, hw, hi⟩ := independent_blocks (u := u) (available_countable ⊥ _)
  rw [hw.profile.1, hw.profile.2]
  exact (Ordered.independent_criterion hd hi bot_le).mp (h w hw.profile ⊥ prime_countable).1

/-- Corollary 6.3. Sharpness for independent support over a real subfield. -/
theorem independentMinimum (hd : 2 ≤ d) (hu : IndependentSupport k u)
    (hk : k ≤ realBase) (hs : 5 ≤ distinct u) (he : Ordered.EvenWeights u) :
    let M := moduliField k ((relationDiagram hd).map u)
    IsLeast (formDegrees M ((relationDiagram hd).map u)) 2 ∧
    IsLeast (formDegrees M ((outputDiagram hd).map u)) 2 := by
  have hb : Ordered.unmarkedBound u = 2 := if_pos ⟨hs, he⟩
  rw [← hb]
  exact Ordered.minimum hd hu hk

local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)
#print Ordered.EvenWeights
#print Ordered.QuadraticMarks
#print Ordered.QuadraticExample
#print Ordered.SameRootAction

/-- Corollary 6.3. Same weighted permutation action over ℚ. The first divisor
has integral tables in both diagrams while the second admits no real form. -/
theorem rationalObstruction (hd : 2 ≤ d) (hs : 5 ≤ distinct u) (he : Ordered.EvenWeights u) :
    ∃ v w, SameBlocks u v ∧ SameBlocks u w ∧
      (Ordered.QuadraticMarks ℚ₀ hd v ∧ Ordered.QuadraticExample ℚ₀ hd w) ∧
      (∀ t r, Separates v t → Separates w r → Ordered.SameRootAction v w t r) ∧
      HasForm ℤ ((relationDiagram hd).map v) ∧ HasForm ℤ ((outputDiagram hd).map v) ∧
      ¬ HasForm ℝ ((relationDiagram hd).map w) ∧ ¬ HasForm ℝ ((outputDiagram hd).map w) := by
  obtain ⟨v, w, hv, hw, _, _, hq, hact, hr, ho, hn, hn'⟩ :=
    Ordered.same_action_opposite_descent hd hs he
  exact ⟨v, w, hv, hw, hq ℚ₀ Ordered.rational_real, hact, hr, ho, hn, hn'⟩
end

section
open TerminalQuartic

#print TerminalQuartic.Vertex.form
#print TerminalQuartic.normal
#print TerminalQuartic.Q.regular
#print TerminalQuartic.Relation.value
#print TerminalQuartic.special
#print TerminalQuartic.edge
#print TerminalQuartic.level
#print TerminalQuartic.Vertex.value

/-- Proposition 6.4. Each list is bijective. The two lists have the same covers
and presentation dimensions. The parameter none means ∞. -/
theorem quarticDiagrams (v w : Vertex) :
    Function.Bijective TerminalQuartic.diagram ∧ Function.Bijective Relation.diagram ∧
    Has (TerminalQuartic.diagram v).out.val v.form ∧
    Relation.Holds (Relation.diagram v).out.val v.form ∧
    (Arrow (TerminalQuartic.diagram v) (TerminalQuartic.diagram w) ↔ edge v w) ∧
    (Arrow (Relation.diagram v) (Relation.diagram w) ↔ edge v w) ∧
    fiberDimension (TerminalQuartic.diagram v) = 1 + level v ∧
    fiberDimension (Relation.diagram v) = 1 + level v :=
  ⟨TerminalQuartic.diagram.bijective, Relation.diagram.bijective, diagram_has v,
    (Relation.vertex_iff v).mpr rfl, TerminalQuartic.arrow_iff v w, Relation.arrow_iff v w,
    TerminalQuartic.dimensions v, Relation.dimensions v⟩

/-- Proposition 6.4. In the adjunction we use 0 at ∞ and for the three constant
vertices. The prime subfield ⊥ consists precisely of the rational numbers. -/
theorem quarticFields (k : Subfield ℂ) (v : Vertex) :
    let A := TerminalQuartic.diagram v
    let B := Relation.diagram v
    moduliField k A = (IntermediateField.adjoin k {v.value}).toSubfield ∧
    moduliField k B = (IntermediateField.adjoin k {v.value}).toSubfield ∧
    HasForm (moduliField k A) A ∧ HasForm (moduliField k B) B ∧
    (HasForm k A ↔ v.value ∈ k) ∧ (HasForm k B ↔ v.value ∈ k) ∧
    (HasForm ℤ A ↔ v.value ∈ (⊥ : Subfield ℂ)) ∧
    (HasForm ℤ B ↔ v.value ∈ (⊥ : Subfield ℂ)) :=
  ⟨TerminalQuartic.field_of_moduli k v, Relation.field_of_moduli k v,
    TerminalQuartic.descends k _, Relation.descends k _, TerminalQuartic.hasForm_iff k v,
    Relation.hasForm_iff k v, TerminalQuartic.integral_iff v, Relation.integral_iff v⟩
end

end FiniteHilbert.Geometry
end
