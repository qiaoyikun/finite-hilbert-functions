import FiniteHilbert

/-! Small, kernel-checked uses of the classification and the calculator. -/

open HilbertModality FiniteHilbert FiniteHilbert.Calculator


-- Inclusion-maximal chains counted as subsets of actual isomorphism classes.
example : chainProfile? [1,3,4] = some [(4,1),(5,2)] := by decide
example : chainProfile? [1,3,2,1] = some [(5,10),(6,20)] := by decide
example : chainProfile? [1,2,2,2,1,1,1,1] = some [(5,5)] := by decide
example : chainProfile? [1,3,2,2,2,2,2] = some [(9,228)] := by decide
example : chainProfile? [1,4,2] = none := by decide

example : Nat.card (Flag (Classes [1,3,2,1])) = 30 := by
  have h := chainProfile?_correct (H := [1,3,2,1]) (p := [(5,10),(6,20)]) (by decide)
  exact h.2.1

example : Nat.card (Flags.Sized (Classes [1,3,4]) 6) = 2 := by
  have h := chainProfile?_correct (H := [1,3,4]) (p := [(4,1),(5,2)]) (by decide)
  exact ((h.2.2 5 2).mp (by decide)).1


-- A fixed length already has continuum many maximal chains.
example (k : Subfield ℂ) [Countable k] :
    ∃ d, Nonempty (Flags.Level k [1,4,2] d 0 ≃ ℕ) ∧
      Nonempty (Flags.Level k [1,4,2] d 1 ≃ ℂ) := by
  obtain ⟨e⟩ := (continuum_iff [1,4,2]).mp (by decide)
  obtain ⟨d,hd⟩ := Flags.infinite_length (e.infinite_iff.mpr inferInstance)
  exact ⟨d,Flags.level_algebraic k hd,
    Flags.level_continuum k Nat.zero_lt_one ((Flags.infinite_iff_level_one k).mp hd)⟩

-- All targets are allowed, even when the ambient diagram is infinite.
example (a : Classes [1,4,8]) :
    (Diagrams.pathsFrom a 3 3).Finite := Diagrams.unit_drop_paths _ _

example : counts? [1] = some (1,0) := by decide
example : counts? [1,3,2] = some (8,9) := by decide
example : counts? [1,3,2,1] = some (18,31) := by decide
example : counts? [1,2,2,2,1] = some (7,8) := by decide
example : counts? [1,2,2,2,1,1,1,1] = some (9,11) := by decide
example : counts? [1,2,3,2,1,1] = some (13,22) := by decide
example : counts? [1,2,3,2,1,1,1,1] = some (14,24) := by decide
example : counts? [1,3,2,2] = some (16,25) := by decide
example : counts? [1,3,2,2,2,2,2] = some (34,61) := by decide

-- Rankability allows different maxima to have distinct ranks.
example : chains? [1,3,2] = some ⟨[4,5],false⟩ := by decide
example : chains? [1,3,2,1] = some ⟨[5,6],true⟩ := by decide
example : chains? [1,3,4] = some ⟨[4,5],false⟩ := by decide
example : chains? [1,3,2,2] = some ⟨[6],true⟩ := by decide
example : chains? [1,3,2,2,2,2] = none := by decide
example : HasLength (Classes [1,3,2,1]) 5 :=
  ((Row.f9tail 1 le_rfl).hasLength_iff 5).mpr (by decide)

-- The two gaps in F7 and the resonance in F10.
example : Nonempty (Classes [1,2,3,2,1] ≃ ℂ) := (continuum_iff _).mp (by decide)
example : Nonempty (Classes [1,2,3,2,1,1,1] ≃ ℂ) := (continuum_iff _).mp (by decide)
example : Nonempty (Classes [1,3,2,2,2,2] ≃ ℂ) := (continuum_iff _).mp (by decide)
example : IsEmpty (Classes [1,2,2,3]) := (empty_iff _).mp (by decide)

-- Pass from a computation to actual unmarked local algebras.
example : Nat.card (Classes [1,3,2,1]) = 18 ∧ coverCount (Classes [1,3,2,1]) = 31 :=
  Prod.mk.inj (((counts?_correct _ (18,31)).mp (by decide :
    counts? [1,3,2,1] = some (18,31))).2.2)

-- The same result simultaneously for every positive tail, with two components.
example (s : ℕ) (hs : 1 ≤ s) :
    let H := [1,3,2] ++ block 1 s
    Nat.card (Classes H) = 18 ∧ coverCount (Classes H) = 31 ∧ Nat.card (Components H) = 2 :=
  let r := Row.f9tail s hs
  ⟨r.counts.vertices,r.counts.covers,r.components⟩

-- F6 exhibits two incomparable intermediate classes.
example : (result (Row.f6 2 le_rfl)).adjacency =
    [("z(z-1)",["z²","z"]),("z²",["1"]),("z",["1"]),("1",["0"]),("0",[])] := by
  decide

-- The closed formulas agree with all the length-six counts.
example : byLength 6 = ⟨8,0,8,25,20,8⟩ := by
  obtain ⟨_,hn,hv,hc⟩ := Length.length_six
  rw [byLength_correct,Length.exact_components,Counts.a_eq,← Length.num_f,
    Counts.g_small le_rfl,hn,hv,hc]
  rfl

-- Count the closed orbits even on an infinite locus.
example : Nat.card (Monomial.Closed [1,3,3]) = 2 := by
  rw [← closedCount_correct]
  decide

example : Nat.card (Monomial.Closed [1,4,2]) = 1 := by
  rw [← closedCount_correct]
  decide

example : (closedList [1,3,3]).length = 2 := by
  rw [(closedList_correct _).2.1]
  decide

example : closedList [1] = [[[]]] := by
  have hd : Monomial.Enumerate.diagrams [1] = {{0}} := by decide
  simp [closedList,hd,standardWords,letters]

example (H : HF) (ha : Admissible H) (hn : embDim H ≤ 2) :
    Nat.card (Monomial.Closed H) = 1 := Monomial.binary_closed ha hn

example : Nonempty (Edges (Classes [1,4,2]) ≃ ℂ) := by
  obtain ⟨e⟩ := (continuum_iff [1,4,2]).mp (by decide)
  letI := e.infinite_iff.mpr inferInstance
  exact Moduli.edge_continuum _

-- The generating polynomial and the faster count query.
example : Nat.card (Monomial.Closed [1,4,5]) = 2 := by
  rw [← closedCount_correct]
  decide

example : closedCount [1,10^6,3] = 2 := by decide
example : closedCount [1,3,7] = 0 := by decide

example (n : ℕ) (hn : 0 < n) :
    Nat.card (Monomial.Closed [1,n]) +
      ∑ i ∈ Finset.range ((n+1).choose 2), Nat.card (Monomial.Closed [1,n,i+1]) = 2^n := by
  have hf : fullSequence n 1 = [1,n] := by
    simp [fullSequence,List.range_succ]
  have hs : Nat.card (Monomial.Closed [1,n]) = 1 :=
    (show Row [1,n] from hf ▸ Row.f1 n 1 hn le_rfl).closed
  rw [hs,← Monomial.Quadratic.total_eq,Monomial.Quadratic.sum_closed hn]
  have : 0 < 2^n := by positivity
  omega

-- Each pencil has exactly one arrow with a drop of two.
example : ∃! p : Classes [1,3,2] × Classes [1,3,2],
    Arrow p.1 p.2 ∧ orbitDimension p.1 - orbitDimension p.2 = 2 :=
  Pencils.unique_drop_two (Or.inl rfl)

-- For any positive k a finite chain has exactly one cover of drop k.
example (k : ℕ) (hk : 0 < k) :
    ∃! p : Classes (Stretch.hilbert (k+1) 1) × Classes (Stretch.hilbert (k+1) 1),
      Arrow p.1 p.2 ∧ orbitDimension p.1 - orbitDimension p.2 = k :=
  Stretch.unique_cover (by omega) le_rfl hk (by omega)

-- The two closed classes need not have equal dimension.
example : ∃ a b : Monomial.Closed [1,3,3,1],
    Presentation.fiberDimension a.val = 2 ∧ Presentation.fiberDimension b.val = 4 := by
  obtain ⟨a,b,_,_,ha,hb⟩ := Monomial.unequal_closed
  exact ⟨a,b,congrArg Dimensions.presentation ha,congrArg Dimensions.presentation hb⟩

example (A : LocalModel) {H : HF} (h : HasHilbert A H) :
    let a : Classes H := Quotient.mk (algebraIsomorphism H) ⟨A,h⟩
    Presentation.fiberDimension a + Module.finrank ℂ (Derivation ℂ A.carrier A.carrier) =
      embDim H * radicalDim H := (intrinsic_dimensions h).2

example (a : Classes [1,3,3]) : 2 ≤ Presentation.fiberDimension a :=
  (Presentation.lower_bound a (by decide)).1

-- Duality also applies when both sets of classes are infinite.
example : Nonempty (Classes [1,4,2] ≃ₜ Classes [1,4,8]) :=
  ⟨SymSq.dualHomeomorph (by decide) (by decide) (by decide) (by decide)⟩

example (k : ℕ) : ModalityAtLeast [1,5,6] k ↔ ModalityAtLeast [1,5,9] k :=
  SymSq.dual_modality (by decide) (by decide) (by decide) (by decide) k

example : ModalityExactly [1,4,8] 1 := SymSq.two_relations_four

-- Binary strings have unit drops even when the diagram branches.
example (a b : Classes [1,2,2,2,1,1,1,1]) (h : Arrow a b) :
    orbitDimension b + 1 = orbitDimension a :=
  (FiniteHilbert.Binary.Long.unit (t := 2) (s := 4) (by decide) (by decide)).2 h

example (s : ℕ) (i : Fin 3) :
    Presentation.fiberDimension (ScalarTail.Three.diagram s i) = s+1+i.val :=
  ScalarTail.Three.dimensions s i

-- Both middle vertices of the F6 diamond have the same dimension.
example (s : ℕ) : Presentation.fiberDimension (ScalarTail.Four.diagram s (Fixed.f6.enum 1)) =
    Presentation.fiberDimension (ScalarTail.Four.diagram s (Fixed.f6.enum 2)) := by
  rw [ScalarTail.Four.dimensions,ScalarTail.Four.dimensions]
  rfl

example (a b : Classes [1,2,3,3,3,3]) (h : Arrow a b) :
    Presentation.fiberDimension b + 1 = Presentation.fiberDimension a :=
  (FiniteHilbert.Eight.unit 2 (by decide)).1 h

example (a b : Classes [1,3,5,7]) (h : Arrow a b) :
    orbitDimension a - orbitDimension b = 2 ↔
      a = Eleven.diagram Eleven.basis.some 1 ∧ b = Eleven.diagram Eleven.basis.some 0 :=
  Eleven.exceptional _ _ _ h

example (a b : Classes [1,2,3,2,1,1]) (h : Arrow a b) :
    orbitDimension b + 1 = orbitDimension a :=
  (FiniteHilbert.Seven.unit 0 (by decide)).2 h

example (s : ℕ) : Presentation.fiberDimension (Twelve.diagram s (Fixed.f12.enum 9)) =
    2*(s+2) := by
  rw [Twelve.dimension_list]
  rfl

-- Unequal component dimensions, with the same edge drop in both.
example (s : ℕ) : Presentation.fiberDimension (Nine.R₂ s) -
    Presentation.fiberDimension (Nine.B₂ s) = 2 ∧
    Presentation.fiberDimension (Nine.S₁ s) - Presentation.fiberDimension (Nine.B₂ s) = 1 := by
  obtain ⟨h,k,l⟩ := Nine.principal_dimensions s
  omega

example (m : ℕ) (h : (m+2)%3 ≠ 1) :
    Presentation.fiberDimension (Ten.diagram m h (FiniteHilbert.Ternary.layers m).bot) =
      3*(m+2) := by
  rw [Ten.dimensions,FiniteHilbert.Ternary.layerLevel_zero,add_zero]

-- The all-orbit table is available exactly in the nonempty finite cases.
example : (dimensions? [1,3,3,1]).isSome = false := by decide
example : dimensions? [1,2,1] =
    some ([("1",⟨2,5,4⟩),("0",⟨1,4,5⟩)],[(("1","0"),1)]) := by decide

example (s : ℕ) (hs : 1 ≤ s) :
    Nat.card (Drops.ofSize ([1,3,2] ++ block 1 s) 1) = 31 := by
  rw [(Row.f9tail s hs).drop_count]
  rfl

example (s : ℕ) (hs : 2 ≤ s) :
    Nat.card (Drops.ofSize ([1,3,6] ++ block 1 s) 1) = 12 ∧
    Nat.card (Drops.ofSize ([1,3,6] ++ block 1 s) 2) = 1 := by
  rw [(Row.f12 s hs).drop_count,(Row.f12 s hs).drop_count]
  exact ⟨rfl,rfl⟩

example (n : ℕ) (hn : 3 ≤ n) :
    ¬ UnitSteps (orbitDimension (H := [1,n,(n+1).choose 2-1])) := by
  rw [(Row.f3 n hn).unit_iff]
  change ¬ n-2 = 0
  omega

-- Dimension, closure and grading at the two different sorts of branching.
example : idealDim [1,3,2,1] (Y [1,3,2,1]) = natDim 10 ∧
    lawDim (X [1,3,2,1]) = natDim 28 := (Row.f9tail 1 le_rfl).locus_dimensions

example : ¬ ∀ a : Classes [1,3,2], Moduli.PureLawBoundary a :=
  fun h ↦ (Row.f9zero.grade_iff.mp (Row.f9zero.pure_boundaries.1.mp h)) (.inl rfl)

example (s : ℕ) (hs : 1 ≤ s) :
    ∀ a : Classes ([1,3,2] ++ block 1 s), Moduli.PureIdealBoundary a := by
  let r := Row.f9tail s hs
  apply r.pure_boundaries.2.mpr
  apply r.grade_iff.mpr
  rintro (h|h) <;> have := congrArg List.length h <;> simp [block] at this <;> omega

example : summary? [1,3,2] = some ⟨"F9",8,9,1,1,[4,5],false,
    ("O1",⟨8,18,7⟩),("O8",⟨3,13,12⟩)⟩ := by decide

example : summary? [1,3,2,1] = some ⟨"F9",18,31,2,0,[5,6],true,
    ("R2",⟨10,28,8⟩),("C0",⟨4,22,14⟩)⟩ := by decide

example (n : ℕ) (hn : 2 ≤ n) :
    (summary? [1,n,1]).map Summary.classes = some n := by
  have h : row? [1,n,1] = some (Row.f2 n 1 hn le_rfl) := row?_eq _
  rw [summary?,h]
  rfl

-- Equality in the sharp bound, including examples in positive modality.
example : sharpCount [1,3,3] = 2 := by decide
example : sharpCount [1,3,3,1] = 1 := by decide
example : sharpCount [1,3,3,1,1] = 0 := by decide
example : sharpCount [1,4,10,10] = 2 := by decide
example : sharpCount [1,2,2,1] = 1 := by decide
example : sharpCount [1,2,2,1,1] = 0 := by decide
example (n : ℕ) (hn : 3 ≤ n) :
    Nat.card {a : Classes (Monomial.Sharp.Terminal.half n) //
      Presentation.fiberDimension a = n-1} = 2 := by
  have h := Monomial.Sharp.Terminal.half_count hn
  rwa [Monomial.Sharp.Extremal,Monomial.Sharp.Terminal.half_emb hn] at h

-- Dimensions on the closed part of a quadratic layer.
open Monomial.Quadratic in
example (n q : ℕ) (hn : 2 ≤ n) (hq : 0 < q) :
    ((n.choose 2,1) ∈ closedProfile [1,n,q]) ↔
      q = n^2/4 ∨ q = (n+1)^2/4 := by
  rw [(closedProfile_correct _).2]
  change 0 < 1 ∧ 1 = Nat.card (ClosedAt n q (n.choose 2)) ↔ _
  rw [largest_count hn hq]
  split <;> simp_all

example : (2,2) ∈ closedProfile [1,3,3] := by
  change (embDim [1,3,3]-1,2) ∈ closedProfile [1,3,3]
  rw [closedProfile_sharp]
  decide

example : ((closedProfile [1,6,10]).map Prod.snd).sum = 5 := by
  rw [closedProfile_total]
  decide

-- Maxima at a fixed length. Ties include all attaining Hilbert functions.
section
open FiniteHilbert.Length FiniteHilbert.Length.Maxima

example : (functions 86).sup (fun H ↦ Nat.card (Classes H)) = 252 := by
  rw [← class_maximum]
  rfl

example : (functions 86).sup (fun H ↦ coverCount (Classes H)) = 493 := by
  rw [← cover_maximum]
  rfl

example : (maximizers .covers 88).card = 2 := by rw [count_maximizers]; decide
example : (maximizers .classes 88).card = 1 := by rw [count_maximizers]; decide
example : (answer .covers 19).winners = [[1,3,2] ++ block 1 13] := rfl
example : (answer .classes 19).winners = [[1] ++ block 2 5 ++ block 1 8] := rfl

example (l : ℕ) (hl : 89 ≤ l) :
    ∃ H, H ∈ maximizers .classes l ∧ H ∈ maximizers .covers l :=
  (common_iff (by omega : 0 < l)).mpr (by omega)

end

-- Read a multiplication table from the printed data. The indices start at zero.
example (H : HF) (r : Row H) (a : Classes H) :
    ∃ S : SparseTable, (display r a,S) ∈ tables r ∧ S.rank = radicalDim H ∧
      ∃ B : Basis (Fin S.rank) ℂ (powerSpace a.out.val 1),
        ∀ i j, (B i).val * (B j).val = ∑ k, (S.read i j k : ℂ) • (B k).val := by
  let S := (r.tableZ (r.iso.symm a)).sparse
  have hs : S.Represents a := ((r.tableZ_iff _ _).mpr (r.iso.apply_symm_apply a)).sparse
  exact ⟨S,(mem_tables r _).mpr ⟨a,rfl⟩,hs.rank_eq,hs.basis⟩

example (a : Monomial.Closed [1,3,3,1]) :
    ∃ p ∈ closedTables [1,3,3,1], p.2.Represents a.val := by
  obtain ⟨t,ht,ha⟩ := (closedTables_correct _).2.1 a
  exact ⟨_,ht,ha⟩

-- Forms are finite free over the given coefficient ring.
example (a : Classes [1,3,4]) : Descent.HasForm ℚ a :=
  (Descent.finite_iff_forms ℚ _).mp Row.f11a.finite a

example : Nonempty ({a : Classes [1,4,8] // ¬ Descent.HasForm ℚ a} ≃ ℂ) := by
  apply Descent.continuum_without_form
  exact not_finite_iff_infinite.mp fun hf ↦
    (finitelyManyClasses_iff_not_one _).mp ((classes_finite_iff _).mp hf)
      SymSq.two_relations_four.1

-- Parameter counts are defined through unital forms up to isomorphism.
example (k : Subfield ℂ) [Countable k] :
    (∀ a : Classes [1,4,8], Parameters.count k a = 0 ∨ Parameters.count k a = 1) ∧
    Nonempty ({a : Classes [1,4,8] // Descent.HasForm (Parameters.fieldOf k ∅) a} ≃ ℕ) ∧
    Nonempty ({a : Classes [1,4,8] // Parameters.count k a = 1} ≃ ℂ) :=
  Parameters.modality_one k SymSq.two_relations_four

example (k : Subfield ℂ) [Countable k] (H : HF) (n : ℕ) (h : ModalityExactly H n) :
    Set.range (Parameters.count (H := H) k) = Set.Iic n :=
  Parameters.spectrum k h

example (k : Subfield ℂ) [Countable k] (H : HF) (r : Row H) (a : Classes H) :
    Parameters.count k a = 0 := by
  letI := r.finite
  exact Parameters.finite_stratum k (Set.toFinite (Moduli.stratum H (orbitDimension a))) a rfl

-- The relation on unmarked classes is pulled back to *all* representing tables.
example (H : HF) :
    ConstructibleSet (Fibers.graph (Moduli.pairLaws (Arrow (P := Classes H)))) :=
  Moduli.hasse_graph H

example (H : HF) (b : Classes H) (h : Countable {a // Arrow a b}) :
    Finite {a // Arrow a b} :=
  ((Moduli.constructible_sources b).finite_iff_countable.mpr (Set.countable_coe_iff.mp h)).to_subtype

-- Realized valency pairs are finite in number even on an infinite locus.
example : (Set.range (Moduli.valencies (H := [1,4,8]))).Finite :=
  Moduli.finite_valencies _

example (H : HF) : Moduli.Constructible {a : Classes H | (Moduli.valencies a) = (⊤,0)} :=
  Moduli.valency_locus H _

-- A specialization of codimension one cannot acquire more parameters.
example (k : Subfield ℂ) [Countable k] (H : HF) (a b : Classes H)
    (h : Arrow a b) (hd : orbitDimension b + 1 = orbitDimension a) :
    Parameters.count k b ≤ Parameters.count k a :=
  Parameters.drop_one k h.1.le hd

-- The countable elementary diagram for the quadratic modality-one example.
example : (Diagrams.algebraic (algebraMap ℚ ℂ).fieldRange [1,4,8]).IsElementary :=
  Diagrams.elementary _ _

example (k : Subfield ℂ) (H : HF) :
    ∃ L : IntermediateField k ℂ, FiniteDimensional k L ∧
      ∀ a : Classes H, ∃ b : Classes H, Descent.HasForm L b ∧
        orbitDimension b = orbitDimension a ∧ Moduli.valencies b = Moduli.valencies a :=
  Diagrams.uniform_valencies k H

-- Least algebraically closed fields and the cost of a whole chain.
example (k : Subfield ℂ) (H : HF) (a : Classes H) :
    IsLeast {L : Subfield ℂ | k ≤ L ∧ IsAlgClosed L ∧ Descent.HasForm L a}
      (Parameters.classField k a) :=
  Parameters.classField_isLeast k a

example (k : Subfield ℂ) [Countable k] (H : HF) (a b : Classes H) (h : b < a)
    (hd : orbitDimension b + 1 = orbitDimension a) :
    Descent.HasForm (Parameters.classField k a) b :=
  (Parameters.classField_le_iff (Parameters.base_le_classField k a)).mp
    (Parameters.field_of_drop_one k h hd)

example (k : Subfield ℂ) [Countable k] (H : HF) (a : Classes H) :
    Finite (Moduli.Targets a) ↔ ∀ b, Arrow a b → Descent.HasForm (Parameters.classField k a) b := by
  rw [Parameters.finite_targets_iff k]
  exact forall_congr' fun b ↦ forall_congr' fun _ ↦
    Parameters.classField_le_iff (Parameters.base_le_classField k a)

example (k : Subfield ℂ) [Countable k] (H : HF) (f : ℕ → Classes H)
    (h : f 0 < f 1) (h' : f 1 < f 2) (hd : orbitDimension (f 0) + 3 = orbitDimension (f 2)) :
    Parameters.jointRank (Parameters.classField k (f 2)) f (Set.Iic 2) ≤ 1 := by
  have hm := Parameters.chain_relative_bound k f 2 (by
    intro i hi
    interval_cases i <;> assumption)
  omega

-- The second proof uses equivariance of the annihilator correspondence.
example : ModalityExactly [1,4,8] 1 := SymSq.two_relations_by_fields

noncomputable example (k : Subfield ℂ) :
    Diagrams.algebraic k [1,4,2] ≃o Diagrams.algebraic k [1,4,8] := SymSq.twoEight k

example (k : Subfield ℂ) (a : Classes [1,4,2]) :
    Parameters.classField k (SymSq.dualEquiv (n := 4) (q := 2) (r := 8)
      (by decide) (by decide) (by decide) (by decide) a) = Parameters.classField k a :=
  SymSq.dual_field _ _ _ _ k a

-- Uncountable base fields and non-algebraically closed fields are allowed.
example (H : HF) (a : Classes H) (k : Subfield ℂ) :
    ∃ E : IntermediateField (Parameters.moduliField k a) ℂ,
      FiniteDimensional (Parameters.moduliField k a) E ∧ Descent.HasForm E a ∧
      Module.finrank (Parameters.moduliField k a) E ≤
        (Parameters.lawSection (radicalDim H)).bound :=
  Parameters.bounded_descent k a

example (H : HF) (a : Classes H) (k : Subfield ℂ) [IsAlgClosed k] :
    Descent.HasForm k a ↔ Set.range (Parameters.code a) ⊆ k := Parameters.form_iff_code

example (H : HF) (a : Classes H) (k : Subfield ℂ) (ha : Parameters.count k a = 0) :
    Module.finrank k (Parameters.moduliExtension k a) = (Parameters.classOrbit k a).ncard :=
  (Parameters.classOrbit_degree (Parameters.classOrbit_finite_iff.mpr ha)).2

example (H : HF) (a b : Classes H) (k : Subfield ℂ) (h : Arrow a b)
    [Finite (Moduli.Targets a)] :
    Module.finrank (Parameters.moduliField k a)
      (Parameters.moduliExtension (Parameters.moduliField k a) b) ≤ {x | Arrow a x}.ncard :=
  (Parameters.target_degree k h).2.2

example (k : Subfield ℂ) (a : Classes [1,4,2]) :
    Parameters.moduliField k (SymSq.dualEquiv (n := 4) (q := 2) (r := 8)
      (by decide) (by decide) (by decide) (by decide) a) = Parameters.moduliField k a :=
  SymSq.dual_moduliField _ _ _ _ k a

-- The constructible image has the predicted dimension on the two dual loci.
example : affineDim (Set.range (Parameters.code (H := [1,4,8]))) = natDim 1 :=
  (Parameters.code_modality_exact _ _).mpr SymSq.two_relations_by_fields

example (H : HF) :
    ConstructibleSet (Fibers.graph (Parameters.pairCodes (Arrow (P := Classes H)))) :=
  Parameters.code_hasse H

example (H : HF) : Finite (Classes H) ↔ ∀ a : Classes H, Descent.HasForm ℝ a :=
  Descent.finite_iff_real H

example (H : HF) (L : Subfield ℂ) (h : L ≠ ⊤) [Infinite (Classes H)] :
    Nonempty ({a : Classes H // ¬ Descent.HasForm L a} ≃ ℂ) :=
  Descent.proper_continuum h H

example {H : HF} (a : Monomial.Closed H) :
    Set.range (Parameters.code a.val) ⊆ (⊥ : Subfield ℂ) :=
  Descent.closed_code a

example : ¬ ∀ a : Classes [1,4,2], Descent.HasForm ℝ a := by
  intro h
  have hf := (Descent.finite_iff_real [1,4,2]).mpr h
  obtain ⟨e⟩ := (continuum_iff [1,4,2]).mp (by decide)
  exact not_finite_iff_infinite.mpr (e.infinite_iff.mpr inferInstance) hf

-- A dual modality-one pair over an arbitrary base. Exactly one available
-- parameter is enough to see all the one-parameter classes.
example (k : Subfield ℂ) :
    Nonempty ({a : Classes [1,4,8] // Parameters.count k a = 1} ≃ ℂ) ↔
      (1 : Cardinal) ≤ Algebra.trdeg k ℂ := by
  simpa only [Parameters.Available,Nat.cast_one,and_iff_right SymSq.two_relations_by_fields.1] using
    (Parameters.positive_over (H := [1,4,8]) k Nat.zero_lt_one)

-- Vanishing of the count over the real numbers is compatible with
-- failure of real descent, even on a modality-one locus.
example : Nonempty (↥{a ∈ (Set.univ : Set (Classes [1,4,8])) |
    Parameters.count Parameters.realBase a = 0 ∧
    Module.finrank Parameters.realBase (Parameters.moduliExtension Parameters.realBase a) = 2 ∧
    ¬ Descent.HasForm ℝ a} ≃ ℂ) := by
  obtain ⟨e⟩ := (continuum_iff [1,4,8]).mp (by decide)
  letI := e.infinite_iff.mpr inferInstance
  exact Parameters.real_obstruction (Moduli.constructible_classes _) Set.infinite_univ

example (H : HF) (k : Subfield ℂ) [Infinite (Classes H)] :
    Nonempty (Diagrams.algebraic k H ≃ k) := Diagrams.algebraic_equiv k H

example (H : HF) (a : Classes H) (k : Subfield ℂ)
    (h : Parameters.classField k a ≠ ⊤) :
    Finite (Moduli.Targets a) ↔
      ∀ b, Arrow a b → Parameters.classField k b ≤ Parameters.classField k a :=
  Parameters.finite_targets_iff_of_ne_top h

example (H : HF) (a : Classes H) (d : ℕ)
    (h : (Diagrams.pathsFrom a d (d+1)).Infinite) :
    affineDim (Diagrams.pathCodes a d (d+1)) = natDim 1 :=
  Diagrams.one_extra_dimension h

example (H G : HF) (f : Classes H ≃ Classes G)
    (h : Moduli.ConstructibleRel (fun a b ↦ f a = b)) (r : ℕ) :
    ModalityAtLeast H r ↔ ModalityAtLeast G r :=
  Moduli.modality_of_graph f h r

-- Conjugation counts at one level distinguish modality zero, one and at least two.
example (k : Subfield ℂ) : (Parameters.orbitsAt k [1,3,2] 0).ncard = 8 :=
  Parameters.row_orbits_zero Row.f9zero k

example (k : Subfield ℂ) [IsAlgClosed k] (h : k ≠ ⊤) :
    (Parameters.orbitsAt k [1,4,8] 1).Finite ∧
    (Parameters.orbitsAt k [1,4,8] 1).Nonempty :=
  (Parameters.modality_by_orbits _ (Parameters.available_one_iff.mpr h)).mp
    SymSq.two_relations_by_fields

noncomputable example (k : Subfield ℂ) (r : ℕ) :
    Parameters.orbitsAt k [1,4,2] r ≃ Parameters.orbitsAt k [1,4,8] r :=
  Parameters.dualOrbits (by decide) (by decide) (by decide) (by decide) k r

example (k : Subfield ℂ) [Countable k] :
    Nonempty (Parameters.orbitsAt k [1,5,2] 1 ≃ ℕ) := by
  obtain ⟨e⟩ := Parameters.orbitsAt_equiv (pencil_lower (n := 5) (by decide))
    (Parameters.available_countable k 1)
  exact (nonempty_equiv_of_countable (α := k) (β := ℕ)).map e.trans

-- A single scalar on the dual pencil covers all but finitely many
-- values, with a common bound even at the exceptional fibres.
example : ∃ (P : Parameters.Rows [1,4,8] 1) (N : ℕ),
    (Set.range (Parameters.scalar [1,4,8] P))ᶜ.Finite ∧
    ∀ t, {a | Parameters.scalar [1,4,8] P a = t}.Finite ∧
      {a | Parameters.scalar [1,4,8] P a = t}.ncard ≤ N :=
  (Parameters.modality_one_scalar _).mp SymSq.two_relations_by_fields

-- Three scalar coefficients suffice to separate all classes, and
-- generate the field of moduli over every base simultaneously.
example : ∃ P : Parameters.Rows [1,4,8] 3,
    Function.Injective (Parameters.linearCode [1,4,8] P) ∧
    ∀ (k : Subfield ℂ) a, Parameters.valueField k (Parameters.linearCode [1,4,8] P) a =
      Parameters.moduliField k a :=
  Parameters.separating_code (m := 1) SymSq.two_relations_by_fields.2

-- At least two parameters prevent a finite-fibre equivariant map to the line.
example (k : Subfield ℂ) [Countable k] :
    ¬ ∃ f : Classes [1,5,2] → Fin 1 → ℂ,
      Parameters.RespectsTwists k f ∧ ∀ y, {a | f a = y}.Finite := by
  rw [← Parameters.modality_by_finite_map _ (Parameters.available_countable k 1)]
  exact fun h ↦ h (pencil_lower (n := 5) (by decide))

-- A finite list of classes can be separated with a single scalar.
example : ∃ P : Parameters.Rows [1,3,2] 1, Function.Injective (Parameters.linearCode [1,3,2] P) := by
  have h : ModalityAtMost [1,3,2] 0 := by
    apply (Parameters.modality_linear_iff _ _).mpr
    letI := Row.f9zero.finite
    exact ⟨0,fun _ ↦ Set.toFinite _⟩
  obtain ⟨P,hi,_⟩ := Parameters.separating_code h
  exact ⟨P,hi⟩

-- A plane invariant for the two-relation case in dimension four.
-- The second coordinate enumerates the classes in the finite fibre.
open Parameters in
example : ∃ p : LinearParameters [1,4,8] 1,
    Function.Injective p.encode ∧
    (∀ u t, (p.polynomial u).eval t = 0 ↔ ∃! a, p.project a = u ∧ p.lastValue a = t) ∧
    affineDim (Set.range p.encode) = natDim 1 ∧
    ConstructibleSet (Fibers.graph (p.pairs p (Arrow (P := Classes [1,4,8])))) := by
  obtain ⟨p⟩ := (linearParameters_iff _ _).mpr SymSq.two_relations_four.2
  exact ⟨p,p.encode_injective,p.root_unique,(p.modality _).mpr SymSq.two_relations_four,p.hasse_graph⟩

-- A single extra value generates the field of moduli over the parameter field.
open Parameters in
example {H : HF} {m : ℕ} (p : LinearParameters H m) (k : Subfield ℂ) (a : Classes H) :
    (IntermediateField.adjoin (valueField k p.project a) {p.lastValue a}).toSubfield =
      moduliField k a ∧ (p.polynomial (p.project a)).eval (p.lastValue a) = 0 :=
  ⟨p.primitive k a,(p.roots _ _).mpr ⟨a,rfl,rfl⟩⟩

-- At an independent parameter the irreducible factors detect the top orbits.
open Parameters in
example {H : HF} {m : ℕ} (p : LinearParameters H m)
    (k : Subfield ℂ) (u : Fin m → ℂ) (hu : AlgebraicIndependent k u) :
    (factors (p.equationOver k u)).ncard = (orbitsAt k H m).ncard ∧
      (Irreducible (p.equationOver k u) ↔ (orbitsAt k H m).ncard = 1) :=
  ⟨p.top_factors k u hu,p.irreducible_iff k u hu⟩

-- Covers on actual pairs of multiplication tables have tests over the prime field.
open Parameters in
example (H : HF) :
    DefinedOver ⊥ (Fibers.graph (Moduli.pairLaws (Arrow (P := Classes H)))) :=
  laws_hasse_defined H

-- The shorter invariant is reversible by finitely many rational expressions.
open Parameters in
example {H : HF} {m : ℕ} (p : LinearParameters H m) (a : Classes H) :
    PiecewiseRational ⊥ p.decode ∧ p.decode (p.encode a) = {code a} :=
  ⟨p.decode_rational,p.decode_eq a⟩

-- All coefficients are recovered from the m parameters alone.
open Parameters in
example {H : HF} {m : ℕ} (p : LinearParameters H m) :
    ∃ N : ℕ, (∀ u, (p.polynomial u).natDegree ≤ N) ∧
      PiecewiseRational ⊥ (fun u ↦ {fun j : Fin (N+1) ↦ (p.polynomial u).coeff j.val}) := by
  obtain ⟨N,hN⟩ := p.uniform
  exact ⟨N,fun u ↦ (p.degree u).trans_le (hN u),p.coefficients_rational Fin.val⟩

-- The cases for recovering every class are chosen before the root.
open Parameters Codes in
example {H : HF} {m : ℕ} (p : LinearParameters H m) :
    ∃ (N : ℕ) (c : (Fin m → ℂ) → DataIndex (Box (radicalDim H)) N → ℂ),
      PiecewiseRational ⊥ (fun u ↦ {c u}) ∧
      ∀ a, output (c (p.project a)) (p.lastValue a) = code a := by
  obtain ⟨N,c,hc,hs⟩ := p.class_system
  exact ⟨N,c,hc,fun a ↦ (hs _).2.2 a rfl⟩

-- Exact table parametrization for the dual pencil.
open Parameters in
example : Nonempty (NormalForms [1,4,8] 1) ∧ ¬ Nonempty (NormalForms [1,4,8] 0) :=
  (normal_forms_one _).mpr SymSq.two_relations_four

-- Not even an arbitrary complex constructible cover with finite
-- fibres over a line can reach every class of the five-variable pencil.
open Parameters Moduli in
example : ¬ ∃ R : Fibers.Relation (Fin 1) (Tensor [1,5,2]),
    ConstructibleSet (Fibers.graph R) ∧ (∀ u, (R u).Finite) ∧
    ∀ a : Classes [1,5,2], ∃ u, ∃ x ∈ R u, Encodes x a := by
  rw [← modality_tables_iff]
  exact fun h ↦ h (pencil_lower (n := 5) (by decide))
-- Outside the algebraic numbers the diagram agrees with one at a positive integer.
open Parameters Diagrams in
example {H : HF} (p : LinearParameters H 1) :
    ∃ w : ℕ, 0 < w ∧ ∀ u : Fin 1 → ℂ, Transcendental (⊥ : Subfield ℂ) (u 0) →
      Nonempty (Matches (p.fibre (fun _ ↦ (w : ℂ))) (p.fibre u)) := by
  obtain ⟨F,w,s,hw,_,ha,_,h⟩ := p.line_diagram
  exact ⟨w,hw,fun u hu ↦ (h u fun hx ↦ hu (ha _ hx)).2⟩
-- Parameter pairs include repeated values. Cross-fibre arrows are ambient arrows.
open Parameters Diagrams in
example {H : HF} (p : LinearParameters H 1) (u : Fin 2 × Fin 1 → ℂ) :
    ∃ v : Fin 2 × Fin 1 → ℂ, (∀ i, IsAlgebraic (⊥ : Subfield ℂ) (v i)) ∧
      ∃ e : Labelled ((p.configuration (Fin 2)).parts u) ((p.configuration (Fin 2)).parts v),
        ∀ (x : p.fibre (fun i ↦ u (0,i))) (y : p.fibre (fun i ↦ u (1,i))),
          Arrow ((e.part (.inl 0)).iso x).val ((e.part (.inl 1)).iso y).val ↔ Arrow x.val y.val := by
  obtain ⟨v,hv,⟨e⟩⟩ := (p.configuration (Fin 2)).algebraic u
  exact ⟨v,hv,e,fun x y ↦ (e.cross (i := .inl 0) (j := .inl 1) x y).2⟩

open Parameters Diagrams in
example {H : HF} (p : LinearParameters H 1) : (Set.range p.anchored.stratum).Finite :=
  p.anchored.finite_strata
-- Every unit-drop arrow is carried by a symmetric curve.
open Parameters LinearParameters Plane in
example {H : HF} (p : LinearParameters H 1) :
    ∃ g : MvPolynomial Bool (⊥ : Subfield ℂ), Good g ∧
      ∀ a b : Classes H, Arrow a b → orbitDimension b + 1 = orbitDimension a →
        value g (scalar H p.rows a) (scalar H p.rows b) = 0 := by
  obtain ⟨R⟩ := p.pair_rule
  exact ⟨R.g,R.good,fun _ _ h hd ↦ R.on_curve h (Or.inl hd)⟩
-- The same sample arrow tests both projections of the full Hasse relation.
open Parameters Moduli in
example {H : HF} {p : LinearParameters H 1} (R : p.PairRule) :
    (arrowDimension H = natDim 2 ↔ R.sampleArrow) ∧
    ({a : Classes H | Infinite (Sources a)}.Infinite ↔
      {a : Classes H | Infinite (Targets a)}.Infinite) :=
  ⟨R.dimension_two,R.sources_iff.trans R.infinite_iff.symm⟩

open Parameters in
example {H : HF} (ha : Admissible H) (h : OneShape H) :
    arrowDimension H = natDim 1 ∨ arrowDimension H = natDim 2 :=
  arrow_dichotomy ((modality_one_iff_shape ha).mpr h)

-- A complete infinite Hasse diagram. Only one parameter has the second exit.
section
open TerminalQuartic TerminalQuartic.Vertex

example (t : Option ℂ) : Arrow (diagram (regular t)) (diagram triple) :=
  (arrow_iff _ _).mpr trivial

example (t : Option ℂ) :
    Arrow (diagram (regular t)) (diagram double) ↔ t = some (-27 / 64) :=
  arrow_iff _ _

example (t : Option ℂ) : orbitDimension (diagram (regular t)) = 83 :=
  (TerminalQuartic.law_dimensions (regular t)).1

example (s : Flag (Classes [1,2,3,4,1])) :
    (s : Set (Classes [1,2,3,4,1])).ncard = 3 :=
  flag_size s

example : Parameters.arrowDimension [1,2,3,4,1] = natDim 1 :=
  arrow_dimension
end

-- The repeated invariant value alone does not determine the class.
section
open TerminalQuartic

example : Input.classify ⟨1,0,1,0,0⟩ = some (.regular (some (-27/64))) := by
  norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel]
example : Input.classify ⟨1,0,1,0,9⟩ = some .double := by
  norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel]
example : Input.classify ⟨0,0,0,0,1⟩ = some .pure := by
  norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel]
example : Input.classify ⟨0,0,0,0,0⟩ = none := by
  norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel]
example : (Label.regular (some (-27/64))).targets = [.triple,.double] := by
  simp [Label.targets]

example (a : Classes [1,2,3,4,1]) (k : Subfield ℂ) :
    Descent.HasForm (Parameters.moduliField k a) a := descends k a

example (t : ℂ) :
    Descent.HasForm ℤ (diagram (.regular (some t))) ↔ t ∈ (⊥ : Subfield ℂ) :=
  integral_iff _
end

-- An arbitrary last degree. The one-sided upper bounds suffice.
section
open Terminal Presentation

example {n d q r : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (hr : 0 < r)
    (hs : q + r = monomialCount n d) :
    ∃ e : Classes (profile n d q) ≃o Classes (profile n d r),
      ∀ S, familyDimension (e '' S) = familyDimension S :=
  (complementary hn hd hq hr hs).1

example : ModalityExactly [1,3,6,9] 1 := cubics
example : ModalityExactly [1,4,8] 1 := pencils
example : ModalityExactly [1,2,3,4,4] 1 := quartics
end

section
open TerminalQuartic

example : Arrow (Relation.diagram (.regular (some (-27/64)))) (Relation.diagram .double) := by
  rw [Relation.arrow_iff]
  rfl

example : ¬ Arrow (Relation.diagram (.regular none)) (Relation.diagram .double) := by
  simp [Relation.arrow_iff,TerminalQuartic.edge]

example (a : Classes [1,2,3,4,4]) :
    Relation.Holds a.out.val (Input.cast ⟨1,0,1,0,0⟩) ↔
      a = Relation.diagram (Label.regular (some (-27/64))).vertex :=
  Relation.classify_class (by
    norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel])

example (a : Classes [1,2,3,4,4]) :
    Relation.Holds a.out.val (Input.cast ⟨1,0,1,0,9⟩) ↔ a = Relation.diagram Label.double.vertex :=
  Relation.classify_class (by
    norm_num [Input.classify,Input.choose,Input.shear,Input.read,centeredLabel,ordinaryLabel])
end

section
open TerminalQuartic

example (v : Vertex) (k : Subfield ℂ) :
    Descent.HasForm k (Relation.diagram v) ↔ Descent.HasForm k (diagram v) :=
  Relation.form_iff k (diagram v)

example (t : ℂ) :
    Descent.HasForm ℤ (Relation.diagram (.regular (some t))) ↔ t ∈ (⊥ : Subfield ℂ) :=
  Relation.integral_iff _

example (l : Label) :
    (Relation.tableZ l).Represents (Relation.diagram l.vertex) :=
  Relation.table_correct l

example : (Relation.tableZ (.regular (some (-27/64)))).rank = 13 := by decide
example : Relation.dimensionReport .double = ⟨2,145,24⟩ := by decide
end

example :
    TerminalQuartic.Relation.terms (TerminalQuartic.Label.regular (some (-27/64))).entries =
      [(-6, TerminalQuartic.Relation.lastIndex 1)] := by
  norm_num [TerminalQuartic.Relation.terms,TerminalQuartic.Label.entries,TerminalQuartic.fourZ,
    IntegralTable.term]

section
open BinaryForms

example : Nat.card (Classes [1,2,3,3]) = 3 ∧ Nat.card (Classes [1,2,3,1]) = 3 :=
  small_counts (d := 3) (by decide) (by decide)

example : ModalityExactly [1,2,3,4,5,5] 2 ∧ ModalityExactly [1,2,3,4,5,1] 2 :=
  both_modalities (d := 5) (by decide)

example : Nonempty (Presentation.levelSet [1,2,3,4,5,1] 3 ≃ ℂ) :=
  (infinite_top (d := 5) (by decide)).2

example (u : Vec 7) :
    Arrow ((relationDiagram (d := 7) (by decide)).map u)
      ((relationDiagram (d := 7) (by decide)).twoPoint 2) ↔
    3 ≤ distinct u ∧ ∃ i, mult u i = 2 ∨ mult u i = 5 :=
  (relationDiagram (d := 7) (by decide)).arrow_two (k := 2) (by unfold Valid; decide) u

example :
    Arrow ((outputDiagram (d := 7) (by decide)).map (refinePair 7 2))
      ((outputDiagram (d := 7) (by decide)).twoPoint 2) := by
  have hk : Valid 7 2 := by unfold Valid; decide
  exact ((outputDiagram (d := 7) (by decide)).arrow_two hk _).mpr
    ⟨refinePair_count (by decide) hk,(size_iff hk.2).mp (refinePair_size hk)⟩

example : (Presentation.levelSet [1,2,3,4,5,6,7,8,8] 2).ncard = 4 :=
  (relationDiagram (d := 8) (by decide)).two_count.2

example (s : Flag (Classes [1,2,3,4,5,6,1])) :
    (s : Set (Classes [1,2,3,4,5,6,1])).ncard = 3 :=
  (outputDiagram (d := 6) (by decide)).chains s
end

example :
    HilbertModality.idealDim [1,3,6,4] (Y [1,3,6,4]) = natDim 24 := by
  have h := Terminal.shape (n := 3) (d := 3) (q := 4) (r := 6)
    (by decide) (by decide) (by decide) (by decide)
  exact h.ideal_dimension

section
open BinaryForms

example : Moduli.valencies ((relationDiagram (d := 8) (by decide)).one) = (4,0) :=
  (relationDiagram (d := 8) (by decide)).valencies_one (by decide)

example : Moduli.valencies ((outputDiagram (d := 4) (by decide)).twoPoint 2) = (1,1) := by
  rw [Diagram.valencies_two _ (by unfold Valid; decide)]
  simp

example : Nonempty (Moduli.Sources
    ((outputDiagram (d := 4) (by decide)).twoPoint 1) ≃ ℂ) :=
  (outputDiagram (d := 4) (by decide)).continuum_sources (by unfold Valid; decide) (by decide)

example (u v : Fin 6 → ℚ) :
    (relationDiagram (d := 6) (by decide)).rat u =
      (relationDiagram (d := 6) (by decide)).rat v ↔
      ∃ σ : Equiv.Perm (Fin 6), Mobius u (v ∘ σ) :=
  (relationDiagram (d := 6) (by decide)).matches_over_field (Rat.castHom ℂ) u v

example (u v : Fin 7 → ℚ) :
    (BinaryForms.answer u v).arrow = true ↔
      Arrow ((outputDiagram (d := 7) (by decide)).rat u)
        ((outputDiagram (d := 7) (by decide)).rat v) :=
  ((outputDiagram (d := 7) (by decide)).answer_correct u v).2.2.2.1

example :
    coversStep ![(1 : ℚ),2,3,4] ![0,0,0,1] = true ∧
    coversStep ![(1 : ℚ),2,3,4] ![0,0,1,1] = false := by decide

example : incoming ![(0 : ℚ),0,1,1] = some 1 ∧ incoming ![(0 : ℚ),0,0,1] = none := by
  decide
end

section
open BinaryForms

-- Y(Y-X)(Y-2X) vanishes at all three earlier trial points.
private def threeRoots (i : ℕ) := ([0,2/3,-1,1] : List ℚ).getD i 0

example : pivot? 3 threeRoots = some 3 := by decide +kernel

example : (formTables? 3 threeRoots).map (fun p ↦ (p.1,p.2.multiplier,p.2.scaled)) =
    some (3,18,[11,108,972]) := by decide +kernel

example {d : ℕ} (hd : 2 ≤ d) (b : ℕ → ℚ) :
    formTables? d b = none ↔ ∀ i, i ≤ d → b i = 0 := formTables_none hd

example {d : ℕ} (hd : 2 ≤ d) (b : ℕ → ℚ) (hb : full (suffix d) (Rat.castHom ℂ ∘ b) ≠ 0) :
    Descent.HasForm ℤ (atForm hd _ hb) ∧
    Descent.HasForm ℤ ((duality hd).dual (atForm hd _ hb)) :=
  rationalForm_integral hd hb

example {d : ℕ} (hd : 2 ≤ d) (k : Subfield ℂ) (a : Classes (relations d)) :
    Parameters.moduliField k ((duality hd).dual a) = Parameters.moduliField k a :=
  moduli_eq hd k a

example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℚ) :
    (splitTables u).relation.Represents ((relationDiagram hd).rat u) ∧
    (splitTables u).output.Represents ((outputDiagram hd).rat u) := splitTables_correct hd u

end

section

open Presentation Descent

example {H : HF} (k : Subfield ℂ) (a : Classes H) :
    HasForm k a ↔ ∃ p : Space H, classOf p = a ∧ StableOver k p := form_iff_stable

example {H : HF} (a : Classes H) :
    HasForm ℚ a ↔ ∃ S : SparseTable, S.Represents a :=
  integral_iff_rational.symm.trans integral_iff_sparse

-- The lcm of all denominators is one for the zero-dimensional radical.
example : radicalDen (d := 0) (fun _ ↦ 3/5) = 1 := by decide +kernel

example : clearRadical (d := 1) (fun _ ↦ -3/5) (0,0,0) = -3 := by decide +kernel

open Terminal

example {H K : HF} (h : Paired H K) (k : Subfield ℂ) (a : Classes H) :
    HasForm k (h.dual a) ↔ HasForm k a := h.dual_form_iff k a

example {H K : HF} (h : Paired H K) (a : Classes H) :
    HasForm ℤ (h.dual a) ↔ HasForm ℤ a := h.dual_integral_iff a

example {H K : HF} (h : Paired H K) (k : Subfield ℂ) (a : Classes H) :
    Parameters.moduliField k (h.dual a) = Parameters.moduliField k a := h.moduli_eq k a

open BinaryForms

example (a : Classes (outputs 6)) :
    HasForm ℤ a ↔ ∃ t : ℕ → ℚ, (tableReport 6 t).output.Represents a :=
  output_integral_reports (by decide) a

end

section
open LongScalar

example : LongScalar.hilbert 6 8 = [1,2,3,4,5,6,1,1,1] := by decide

example (e : ℕ) (he : 6 < e) :
    ModalityExactly (LongScalar.hilbert 6 e) 2 :=
  LongScalar.modality (by decide) he

example (p q : Polynomial ℂ) (hp : p.natDegree ≤ 4) (hq : q.natDegree ≤ 4) :
    atPolynomial (d := 6) (e := 8) (by decide) (by decide) p =
      atPolynomial (d := 6) (e := 8) (by decide) (by decide) q ↔
    ∃ τ w c : ℂ, w ≠ 0 ∧ c ≠ 0 ∧ ∀ z, q.eval (τ+w*z) = c*p.eval z :=
  atPolynomial_eq (by decide) (by decide) hp hq

example (k : Subfield ℂ) (u : Vec 2) :
    Parameters.count k (LongScalar.algebra (d := 6) (e := 8)
      (by decide) (by decide) (anchored u)) = Parameters.trSize k (Set.range u) :=
  anchored_count (by decide) (by decide) k (by decide) u

end

section
open LongScalar

noncomputable example {d e f : ℕ} (hd : 2 ≤ d) (he : d < e) (hf : d < f) :
    Classes (LongScalar.hilbert d e) ≃o Classes (LongScalar.hilbert d f) :=
  LongScalar.orderIso hd he hf

example (a : Classes (LongScalar.hilbert 7 9)) (u : Vec 5)
    (hu : ¬BinaryForms.Constant u) :
    a ⋖ LongScalar.algebra (d := 7) (e := 9) (by decide) (by decide) u ↔
      ∃ j ∈ exponents u, a = monoClass (d := 7) (e := 9) (by decide) (by decide) j :=
  LongScalar.covers (by decide) (by decide) (by decide) hu

example (e : ℕ) (he : 5 < e) :
    Moduli.valencies (monoClass (d := 5) (by decide) he.le 2) = (2,1) :=
  LongScalar.valencies_mono (by decide) he (by decide) (by decide)

example : Nonempty (Moduli.Sources (monoClass (d := 6) (e := 9)
    (by decide) (by decide) 2) ≃ ℂ) :=
  LongScalar.continuum_sources (by decide) (by decide) (by decide) (by decide) (by decide)

example (e : ℕ) (he : 10 < e) :
    affineDim (Parameters.code '' {a | Arrow a (monoClass (d := 10)
      (by decide) he.le 3)}) = natDim 4 :=
  LongScalar.source_dimension (by decide) he (by decide) (by decide) (by decide)

example {d e : ℕ} (hd : 2 ≤ d) (he : d < e) :
    UnitSteps (orbitDimension (H := LongScalar.hilbert d e)) :=
  (LongScalar.unit hd he).2

end

section
open LongScalar

example {d e : ℕ} (hd : 2 ≤ d) (he : d < e)
    (a : Classes (LongScalar.hilbert d e)) (k : Subfield ℂ) :
    Descent.HasForm (Parameters.moduliField k a) a :=
  LongScalar.descends hd he k a

example {d e : ℕ} (hd : 2 ≤ d) (he : d < e)
    (a : Classes (LongScalar.hilbert d e)) (k : Subfield ℂ) :
    Descent.HasForm k a ↔ ∀ i, coordinates hd he a i ∈ k :=
  LongScalar.coordinate_form hd he k a

example {e : ℕ} (he : 5 < e) (a : Classes (LongScalar.hilbert 5 e)) :
    Descent.HasForm ℤ a ↔ ∃! t : List ℚ, NormalList 3 t ∧
      (tableReport 5 e (entries t)).table.Represents a :=
  LongScalar.unique_list (by decide) he a

example (a b : ℕ → ℚ) :
    Dense.standard 3 a = Dense.standard 3 b ↔
      ofInput (d := 5) (e := 7) (by decide) (by decide) a =
      ofInput (d := 5) (e := 7) (by decide) (by decide) b :=
  LongScalar.standard_rational (d := 5) (e := 7) (by decide) (by decide)

example (a b : ℕ → ℚ) :
    (LongScalar.answer (inspect 9 a) (inspect 9 b)).arrow = true ↔
    Arrow (ofInput (d := 9) (e := 11) (by decide) (by decide) a)
      (ofInput (d := 9) (e := 11) (by decide) (by decide) b) :=
  (LongScalar.answer_correct (d := 9) (e := 11) (by decide) (by decide) a b).2.2.2.1

open Polynomial in
example (e : ℕ) (he : 5 < e) :
    atPolynomial (d := 5) (by decide) he.le (Polynomial.X^3 - 3*Polynomial.X + 1) =
    atPolynomial (d := 5) (by decide) he.le (8*Polynomial.X^3 + 12*Polynomial.X^2 - 1) := by
  apply (atPolynomial_eq (by decide) he (by compute_degree!) (by compute_degree!)).mpr
  exact ⟨-(1/2),1/2,1,by norm_num,one_ne_zero,fun z ↦ by simp; ring⟩

end

section
open LongScalar.Five

example {e : ℕ} (he : 5 < e) :
    Nonempty (Label ≃o Classes (LongScalar.hilbert 5 e)) := ⟨diagram he⟩

example {e : ℕ} (he : 5 < e) (t : Option ℂ) :
    Arrow (R he t) (LongScalar.monoClass (d := 5) (by decide) he.le 2) ↔ t = some 1 := by
  change Arrow ((Label.family t).point he) ((Label.power 2).point he) ↔ _
  rw [arrows]
  by_cases h : t = some 1 <;> simp [Label.lower,h]

example {e : ℕ} (he : 5 < e) (k : Subfield ℂ) (t : ℂ) :
    Descent.HasForm k (R he (some t)) ↔ t ∈ k :=
  definition he k (.family (some t))

end

section
open BinaryForms BinaryForms.Marked

example {d : ℕ} (hd : 2 ≤ d) (u v : Vec d) (i : Fin d) :
    (outputDiagram hd).map u = (outputDiagram hd).map v ↔
      ∃ j, Marked.vector u i = Marked.vector v j :=
  Marked.compare (outputDiagram hd) i

example {d : ℕ} (hd : 2 ≤ d) (u : Vec d) (i : Fin d) (k : Subfield ℂ)
    (hu : ∀ j, mult u j = mult u i → u j = u i) :
    Descent.HasForm (Parameters.moduliField k ((outputDiagram hd).map u))
      ((outputDiagram hd).map u) := by
  rw [output_vertex,BinaryForms.moduli_eq hd]
  exact (distinguished hd k hu).2.2

example {d : ℕ} (hd : 2 ≤ d) (u : Vec d) (k : Subfield ℂ) (P : ℕ → Prop)
    (hn : (vectors u P).Nonempty) :
    Parameters.moduliField k ((outputDiagram hd).map u) =
      (IntermediateField.adjoin k (Set.range (Marked.coeffs u P))).toSubfield :=
  output_moduli hd k hn

example {d m : ℕ} (u : Vec d) (hm : 0 < m) :
    (Marked.equation u (fun n ↦ n = m)).natDegree ≤ d / m :=
  (equation_spec u _).2.2.1.trans_le (Marked.count_bound u hm)

end

section
open BinaryForms BinaryForms.Marked

example {n e : ℕ} (he : n + 2 < e) (hd : 2 ≤ n + 1) :
    Function.Surjective (Marked.forget (relationDiagram hd) he (Nat.lt_succ_self n)) :=
  Marked.surjective _ _ rfl

example {n e d : ℕ} (he : n + 2 < e) (hd : 2 ≤ d) (hn : n < d)
    (x : Punctured he) (B : Classes (outputs d)) :
    B ⋖ Marked.forget (outputDiagram hd) he hn x ↔
      ∃ y : Punctured he, y ⋖ x ∧ Marked.forget (outputDiagram hd) he hn y = B :=
  lift_cover _ _ _ _ _

example (k : Subfield ℂ) :
    (∃ A, Arrow A ((relationDiagram (d := 5) (by decide)).twoPoint 2) ∧
      Parameters.count k A = 1) ↔ Parameters.Available k 1 := by
  rw [Marked.source_spectrum (relation_equivariant (by decide : 2 ≤ 5)) k
    (by unfold Valid; decide : Valid 5 2) (by decide),and_iff_right (by decide)]

end

section

open Moments BinaryForms

-- The same certificate tests two nonsplit binary forms over any embedded field.
example {K : Type*} [Field K] [DecidableEq K] (φ : K →+* ℂ) (b c : ℕ → K)
    {z : OrderAnswer} (h : Moments.answer? 5 b c = some z) :
    ∃ (hb : BinaryForms.full (suffix 5) (φ ∘ b) ≠ 0)
      (hc : BinaryForms.full (suffix 5) (φ ∘ c) ≠ 0),
      z.arrow = true ↔ Arrow (atForm (by decide) _ hb) (atForm (by decide) _ hc) := by
  obtain ⟨hb,hc,h₁,_⟩ := Moments.answer_correct (by decide : 2 ≤ 5) φ b c h
  exact ⟨hb,hc,h₁.2.2.2.1⟩

example (b : ℕ → ℚ) :
    let S := monicSystem 6 b
    let A := atOutput (by decide : 2 ≤ 6) (Rat.castHom ℂ ∘ b)
    Moduli.valencies A = (asENat S.incidence.incoming,↑S.incidence.lower.card) :=
  (monic_report (by decide) (Rat.castHom ℂ) b).2.localData.counts

example (k : Subfield ℂ) (b : ℕ → ℂ) :
    Parameters.moduliField k (atRelation (by decide : 2 ≤ 7) b) =
      (IntermediateField.adjoin k
        (Moments.entries (Moments.send (RingHom.id ℂ) (monicSystem 7 b).signature))).toSubfield :=
  (monic_arithmetic (by decide) (RingHom.id ℂ) b).1.moduli k

end

section

open Moments BinaryForms

-- Two colliding evaluations before the first separating argument.
private def cubicRows : Moments.Grid ℚ := [[8,-6,1],[3,0,2,1],[8,0,4,4]]

example : Moments.value cubicRows 2 = 0 ∧ Moments.value cubicRows 4 = 0 ∧
    Moments.value cubicRows 0 ≠ 0 := by
  norm_num [Moments.value,entry,cubicRows,Moments.height,Finset.sum_range_succ,List.getD]

example : (readVector 3 cubicRows 2) 1 = 1 ∧ (readVector 3 cubicRows 4) 2 = 1 := by
  have h₁ : Finset.Icc (1 : ℕ) 2 = {1,2} := by decide
  have h₂ : Finset.Icc (2 : ℕ) 2 = {2} := by decide
  norm_num [h₁,h₂,readVector,atRoot,Moments.height,cubicRows,Moments.contract,divided,column,entry,
    Finset.sum_range_succ,List.getD]

-- A single marked orbit gives canonical tables for both algebras.
example (b : ℕ → ℚ) (h : Moments.height (monicSystem 5 b).model.2 = 1) :
    let B := (monicSystem 5 b).model.2
    let e : 2 ≤ 5 := by decide
    ∃ s P, modelTables? 5 B (-entry B 0 0) = some (s,P) ∧
      P.relation.Represents (atRelation e (Rat.castHom ℂ ∘ b)) ∧
      P.output.Represents (atOutput e (Rat.castHom ℂ ∘ b)) :=
  (monic_model (by decide) (Rat.castHom ℂ) b).tables_linear h

end

section

open Moments BinaryForms

-- Large degree is allowed. Only the number of distinct support points matters.
example {S : System 25 ℚ} {u : Fin 25 → ℂ} (h : Represents (Rat.castHom ℂ) S u)
    (hs : S.score ≤ 4) :
    ∃ m z s P, firstMark? 25 S.model.2 = some (m,z) ∧
      modelTables? 25 S.model.2 z = some (s,P) ∧ s ≤ 25 ∧
      P.relation.Represents ((relationDiagram (by decide : 2 ≤ 25)).map (-u)) ∧
      P.output.Represents ((outputDiagram (by decide : 2 ≤ 25)).map (-u)) := by
  obtain ⟨m,z,hz⟩ := h.first_mark (by decide) hs
  obtain ⟨s,P,hp⟩ := (h.table (by decide)).first_tables hz
  exact ⟨m,z,s,P,hz,hp⟩

end

section

open Moments BinaryForms Parameters Descent

-- The double point is distinguished. A simple point can cost degree three.
example {u : Fin 5 → ℂ} (hs : distinct u = 4)
    (h₁ : weightCount u 1 = 3) (h₂ : weightCount u 2 = 1) :
    profileBound u = 1 ∧ weightBound u 1 = 3 := by
  have hp : ¬ Marked.Partners u := fun h ↦ (partners_iff.mp h) 2 h₂
  simp [profileBound,weightBound,PairedOrSmall,hs,hp,h₁]

-- A rational simple quintic can need a degree-five extension for any marking.
example : ∃ u : Fin 5 → ℂ, let L := (algebraMap ℚ ℂ).fieldRange
    markingDegree L u = 5 ∧
    HasForm ℤ ((relationDiagram (by decide : 2 ≤ 5)).map u) ∧
    HasForm ℤ ((outputDiagram (by decide : 2 ≤ 5)).map u) ∧ ¬ HasMark L u := by
  obtain ⟨u,_,_,_,ha,hb,_,he,hn,_⟩ := rational_simple (by decide : 2 ≤ 5) le_rfl
  exact ⟨u,he,ha,hb,hn⟩

-- Simultaneous sharpness for every profile over the rationals.
example (u : Fin 8 → ℂ) (hs : distinct u = 6)
    (h₁ : weightCount u 1 = 4) (h₂ : weightCount u 2 = 2) :
    ∃ v, SameBlocks u v ∧ let L := (algebraMap ℚ ℂ).fieldRange
      weightDegree L v 1 = 4 ∧ weightDegree L v 2 = 2 := by
  obtain ⟨v,_,hv,_,_,_,_,_,_,_,he⟩ := rational_profile (by decide : 2 ≤ 8) u
  refine ⟨v,hv,?_,?_⟩
  · rw [he 1 (by omega)]
    simp [weightBound,PairedOrSmall,hs,h₁]
  · rw [he 2 (by omega)]
    simp [weightBound,PairedOrSmall,hs,h₂]

end

section
open BinaryForms Moments Parameters

-- In the simple independent quintic, the five markings together cost 120.
example (k : Subfield ℂ) (u : Fin 5 → ℂ) (hi : AlgebraicIndependent k u)
    (t : ℕ) (ht : Separates u t) :
    let L := coefficientField k u
    Module.finrank L (markField L u t (fun _ ↦ True)) = 120 ∧
      Nonempty ((markField L u t (fun _ ↦ True) ≃ₐ[L] markField L u t (fun _ ↦ True)) ≃*
        Equiv.Perm (Fin 5)) := by
  have h := moduli_le_coefficients (by decide : 2 ≤ 5) k u
  exact ⟨simple_splitting_degree ht (by decide) hi h le_rfl,
    ⟨simpleGalois ht (by decide) hi h le_rfl⟩⟩

-- No independence is used for the divisibility assertion, even for a
-- restricted selection of multiplicities.
example {d : ℕ} (hd : 2 ≤ d) (k : Subfield ℂ) (u : Fin d → ℂ) (t : ℕ)
    (P : ℕ → Prop) :
    let M := moduliField k ((relationDiagram hd).map u)
    Module.finrank M (markField M u t P) ∣ ∏ c, (rootBlock u t P c).card.factorial :=
  markField_divides (k := k) (u := u) (hd := hd) le_rfl t P
end

section
open BinaryForms Moments Parameters Descent Brackets

-- The field of moduli itself suffices before specifying any marks.
example (k : Subfield ℂ) (u : Fin 5 → ℂ) (hu : AlgebraicIndependent k u)
    (t : ℕ) (ht : Separates u t) :
    let hd : 2 ≤ 5 := by decide
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) ∧
    markingDegree M u = 5 ∧ Module.finrank M (markField M u t (fun _ ↦ True)) = 120 := by
  obtain ⟨hr,hc,_,he,hm⟩ := simple_odd (by decide) (by decide) (by decide) hu
  exact ⟨hr,hc,he,(hm t ht).2⟩

-- Odd multiplicity count can also occur in even total degree.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ) (k : Subfield ℂ)
    (hw : weightCount u 2 = 3) (hv : (Marked.vectors u (· = 2)).card = 3) :
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) := by
  change (Marked.marks u (· = 2)).card = 3 at hw
  exact odd_descent (hd := hd) (k := k) le_rfl (hw.symm ▸ (by decide : Odd 3)) (hv.trans hw.symm)
end

section
open BinaryForms Moments Descent Parameters

-- A multiplicity occurring three times needs no individual identification.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ) (k : Subfield ℂ)
    (hw : weightCount u 2 = 3) :
    let M := moduliField k ((relationDiagram hd).map u)
    HasForm M ((relationDiagram hd).map u) ∧ HasForm M ((outputDiagram hd).map u) := by
  change (Marked.marks u (· = 2)).card = 3 at hw
  exact Ordered.odd_marks (hd := hd) (k := k) le_rfl (hw.symm ▸ (by decide : Odd 3))

-- No hypotheses on the degrees of the individual irreducible factors.
example {A : Classes (relations 7)} {C : Classes (outputs 7)} {Y : Grid ℂ}
    (h : ModelTable (by decide) A C Y) :
    let M := (algebraMap ℚ ℂ).fieldRange
    HasForm ℤ A ↔ entries Y ⊆ (M : Set ℂ) :=
  ((h.odd_degree (by decide)).integral).1

-- A cubic multiplicity row in even degree need not have a rational root.
example {A : Classes (relations 10)} {C : Classes (outputs 10)} {B : Grid ℚ}
    (h : ModelTable (by decide) A C (send (Rat.castHom ℂ) B))
    (hr : ((factors 10 B).getD 1 []).length = 4) : FieldTest A C (send (Rat.castHom ℂ) B) := by
  apply h.odd_row (m := 2) (by decide) (by decide)
  rw [show 2 - 1 = 1 from rfl,hr]
  decide
end

section
open BinaryForms Moments Descent Parameters

-- Six independent simple points over a real subfield have costs 2, 6 and 720.
example (u : Fin 6 → ℂ) (hd : 2 ≤ 6) (k : Subfield ℂ)
    (hu : AlgebraicIndependent k u) (hk : k ≤ realBase) (t : ℕ) (ht : Separates u t) :
    let M := moduliField k ((relationDiagram hd).map u)
    IsLeast (formDegrees M ((relationDiagram hd).map u)) 2 ∧
      IsLeast (formDegrees M ((outputDiagram hd).map u)) 2 ∧
      markingDegree M u = 6 ∧ Module.finrank M (markField M u t (fun _ ↦ True)) = 720 := by
  obtain ⟨hr,ho,hm,hs⟩ := Ordered.simple_degrees hd (by decide) hu hk
  exact ⟨hr,ho,hm,hs t ht⟩

-- A real field of moduli does not imply a real model.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ)
    (hs : distinct u = 6) (he : ∀ m, Even (weightCount u m)) :
    ∃ v, SameBlocks u v ∧ moduliField realBase ((relationDiagram hd).map v) = realBase ∧
      ¬ HasForm ℝ ((relationDiagram hd).map v) := by
  obtain ⟨v,hv,_,_,hm,_,hn,_⟩ := Ordered.real_sharp hd (by omega : 5 ≤ distinct u) he
  exact ⟨v,hv,hm,hn⟩
end

section
open BinaryForms Descent Parameters

-- Passing to a cubic extension cannot create an unmarked model.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ) (k : Subfield ℂ)
    (E : IntermediateField (moduliField k ((relationDiagram hd).map u)) ℂ)
    (hf : FiniteDimensional (moduliField k ((relationDiagram hd).map u)) E)
    (h3 : Module.finrank (moduliField k ((relationDiagram hd).map u)) E = 3)
    (ha : HasForm E ((relationDiagram hd).map u)) :
    HasForm (moduliField k ((relationDiagram hd).map u)) ((outputDiagram hd).map u) :=
  (Ordered.odd_extension (k := k) le_rfl hf (by rw [h3]; decide) ha).2

-- An orbit of size three and a genuine descent obstruction force
-- degree six, and every finite field of definition has degree divisible by six.
example {d : ℕ} (hd : 2 ≤ d) (A : Classes (relations d)) (k : Subfield ℂ)
    (hf : (classOrbit k A).Finite) (h3 : (classOrbit k A).ncard = 3)
    (h : ¬ HasForm (moduliField k A) A) :
    IsLeast (formDegrees k A) 6 ∧ ∀ m ∈ formDegrees k ((duality hd).dual A), 6 ∣ m := by
  have hi := Ordered.index hd hf
  simp only [h3,if_neg h] at hi
  exact ⟨hi.1.least,hi.2.divides⟩
end

section
open BinaryForms Descent Parameters Moments
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

-- Rational entries suffice on every divisor with five points of one weight.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ) {m : ℕ} (hm : weightCount u m = 5)
    {Y : Grid ℂ} (hY : ModelTable hd ((relationDiagram hd).map u) ((outputDiagram hd).map u) Y)
    (hr : entries Y ⊆ (ℚ₀ : Set ℂ)) :
    HasForm ℤ ((relationDiagram hd).map u) ∧ HasForm ℤ ((outputDiagram hd).map u) :=
  (Ordered.integral_entry_iff hd u).mpr (.inr ⟨m,by rw [hm]; decide⟩) u ⟨rfl,rfl⟩ Y hY hr

-- A rational table can have no rational root and still give integral models.
-- Another divisor with exactly the same action need not have real models.
example {d : ℕ} (hd : 2 ≤ d) (u : Fin d → ℂ) (hs : 5 ≤ distinct u) (he : Ordered.EvenWeights u) :
    ∃ v w t r, ∃ B C : Grid ℚ, Ordered.SameRootAction v w t r ∧
      send (Rat.castHom ℂ) B = packet v t ∧ send (Rat.castHom ℂ) C = packet w r ∧
      (∀ q : ℚ, modelTables? d B q = none ∧ modelTables? d C q = none) ∧
      HasForm ℤ ((relationDiagram hd).map v) ∧ ¬ HasForm ℝ ((relationDiagram hd).map w) := by
  obtain ⟨v,w,_,_,_,_,hf,ha,hv,_,hw,_⟩ := Ordered.same_action_opposite_descent hd hs he
  obtain ⟨h₁,h₂⟩ := hf _ Ordered.rational_real
  obtain ⟨t,B,ht,hB,_,_,hb⟩ := h₁.table
  obtain ⟨r,C,hr,hC,_,_,hc⟩ := h₂.toQuadraticMarks.table
  exact ⟨v,w,t,r,B,C,ha _ _ ht.1 hr.1,hB,hC,fun q ↦ ⟨hb q,hc q⟩,hv,hw⟩
end

section
open BinaryForms Descent Parameters

-- Already over the reals the universal statement fails first in degree six.
example : ¬ ∀ a : Classes (outputs 6), HasForm (moduliField realBase a) a := by
  rw [Ordered.outputs_descend_iff (by decide : 2 ≤ 6) le_rfl]
  decide

-- The explicit vertices have different fields of definition, but
-- neither the Hasse relation nor the dimension labels separate them.
example :
    let D := relationDiagram (by decide : 2 ≤ 6)
    D.map Ordered.Six.ordinary ≠ D.map Ordered.Six.opposite ∧
    Flags.children (D.map Ordered.Six.ordinary) = {D.twoPoint 1} ∧
    Flags.children (D.map Ordered.Six.opposite) = {D.twoPoint 1} ∧
    Twins (D.map Ordered.Six.ordinary) (D.map Ordered.Six.opposite) := by
  intro D
  obtain ⟨_,_,h₁,h₂,_⟩ := Ordered.Six.hasse D
  exact ⟨Ordered.Six.separate.1,h₁,h₂,Ordered.Six.twins D⟩
end

section
open BinaryForms Descent Parameters
local notation "ℚ₀" => RingHom.fieldRange (algebraMap ℚ ℂ)

-- A proper elementary subdiagram can be isomorphic to the larger one.
example :
    let H := relations 6
    models ℚ₀ H ⊂ fixedClasses ℚ₀ H ∧
      Nonempty (models ℚ₀ H ≃o fixedClasses ℚ₀ H) ∧
      (subdiagram (models ℚ₀ H)).IsElementary ∧ (subdiagram (fixedClasses ℚ₀ H)).IsElementary := by
  let hd : 2 ≤ 6 := by decide
  have h := relation_vertices hd ℚ₀
  have hn : models ℚ₀ (relations 6) ≠ fixedClasses ℚ₀ (relations 6) :=
    mt (relation_sets_equal hd Ordered.rational_real).mp (by decide)
  exact ⟨Set.ssubset_iff_subset_ne.mpr ⟨models_fixed _ _,hn⟩,
    (h.classification h.fixed (by decide)).mpr ⟨Equiv.refl _⟩,
    (relationDiagram hd).elementary (by decide) h.split,
    (relationDiagram hd).elementary (by decide) h.fixed.split⟩

-- Every proper specialization below an arbitrary sextic is integral.
example {a b : Classes (outputs 6)} (h : a < b) : HasForm ℤ a :=
  integral_below_output (by decide) h

-- Each infinite incoming family has the cardinality of the ground field.
example {d : ℕ} (hd : 2 ≤ d) (k : Subfield ℂ) (x : models k (outputs d))
    [Infinite (Moduli.Sources x.val)] : Nonempty ({y : models k (outputs d) // Arrow y x} ≃ k) :=
  (outputDiagram hd).sources_over (by omega) (split_outputs hd k) (models_algebraic k _) x
end

section
open BinaryForms BinaryForms.Marked LongScalar Descent
open LongScalar.Projection

-- Cubics with a triple marking at infinity embed in the sextic diagram.
example {e : ℕ} (he : 5 < e) :
    Function.Injective (forget (relationDiagram (d := 6) (by decide))
      (n := 3) he (by decide)) :=
  (Marked.injective_iff _ _ _).mpr (by decide)

-- Homogenizing the same cubics to degree five loses information.
example {e : ℕ} (he : 5 < e) :
    ¬Function.Injective (forget (outputDiagram (d := 5) (by decide))
      (n := 3) he (by decide)) :=
  mt (Marked.injective_iff _ _ _).mp (by decide)

-- Arbitrary fields, and different lengths of the tail.
example (k L : Subfield ℂ) :
    Nonempty (vertices k 3 6 ≃o vertices L 3 10) ↔ Nonempty (k ≃ L) := by
  rw [classification (by decide) (by decide)]
  simp

example (k L : Subfield ℂ) : ¬Nonempty (vertices k 3 7 ≃o vertices L 4 7) := by
  rw [classification (by decide) (by decide)]
  simp

example (k L : Subfield ℂ) : Nonempty (vertices k 2 6 ≃o vertices L 2 7) :=
  (classification (by decide) (by decide) k L).mpr ⟨rfl,.inl le_rfl⟩

-- Every strict specialization has an integral model.
example {n e : ℕ} (he : n+2 < e) {x y : Space n e} (h : x < y) :
    HasForm ℤ x := integral_below he h
end

section
open BinaryForms SourceQuery
-- Equal numbers of upper covers at the bottom, different terminal degrees.
example : ¬Nonempty (Classes (relations 6) ≃o Classes (outputs 7)) :=
  mt (Common.terminal_orders (by decide) (by decide)).mp (by decide)

-- The two-point labels 2 and 3 have a unique common upper cover in degree six.
example (k : Subfield ℂ) :
    Correct k (models k (relations 6))
      (Common.sources (relationDiagram (d := 6) (by decide)) {2,3}) (.finite 1) := by
  have h := (both_diagrams (d := 6) (js := [2,3]) (R := .finite 1)
    (by decide) k (by decide)).1
  simpa using h

-- In degree seven the same labels give a one-parameter family.
example : binary? 7 [3,2,3] = some (.infinite 1) := by decide
example : binary? 8 [2,3,4] = some .empty := by decide

-- Bound three, exponent two. Both the quadratic and the cubic contribute.
example {e : ℕ} (he : 5 < e) (k : Subfield ℂ) :
    Correct k (LongScalar.Projection.vertices k 3 e)
      (LongScalar.Common.family (n := 3) he {2}) (.finite 2) := by
  have h := scalar_input (n := 3) (js := [2]) (R := .finite 2) he k (by decide)
  simpa using h

example : scalar? 8 [1,3,5] = some (.infinite 1) := by decide
example : scalar? 8 [0,1] = none := by decide
end

section
open OrderShape

-- Same pair (9,11). Maximal chains distinguish the two specialization orders.
example : ¬Nonempty (Classes [1,2,2,2,2,1] ≃o Classes [1,2,2,2,1,1,1,1]) :=
  short_ne_long 4 le_rfl

-- Both a short F4 and F6 give the five-vertex order.
example : Nonempty (Classes [1,2,2,1] ≃o Classes [1,2,3,4,1,1]) :=
  (shape_iff (Row.f4one 1 le_rfl) (Row.f6 2 le_rfl)).mpr rfl

example : Calculator.sameOrder? [1,3,2] [1,3,4] = some true := by decide
example : Calculator.sameOrder? [1,2,2,2,2,1] [1,2,2,2,1,1,1,1] = some false := by decide
example : Calculator.sameOrder? [1,3,3] [1,3,2] = none := by decide

example : Nat.card (Types 6) = 6 := (count_types 6).trans (by decide)
example : Nat.card (Types 88) = 112 := (count_types 88).trans (by decide)
end

section
-- Distinct functions with the same number of vertices and covers at fixed length.
example : (Inverse.solve 9 3 2).map Inverse.Solution.expand =
    [[1,3,1,1,1,1,1],[1,3,5],[1,2,3,1,1,1],[1,2,3,3]] := by decide
example : (Inverse.solve 10 9 11).map Inverse.Solution.expand =
    [[1,2,2,2,2,1]] := by decide
example : (Inverse.solve 11 9 11).map Inverse.Solution.expand =
    [[1,2,2,2,1,1,1,1]] := by decide
example : Inverse.solve 12 9 12 = [] := by decide
example : (Inverse.recoverable 88).card = 109 := by
  rw [← Inverse.recoverableCount_eq]
  decide +kernel

-- A period-three correction after adding the two counts.
example : Nat.card (OrderShape.Types 88) + Counts.g 88 = 181 :=
  (CountReduction.cancellation (by decide : 31 ≤ 88)).trans (by decide)
end

section
-- In arbitrary bases, including bases not adapted to the radical.
example {A : LocalModel} {ι : Type} [Fintype ι] (U : Basis ι ℂ A.carrier) :
    affineDim (Set.range (fullMatrix U U)) =
      natDim (Module.finrank ℂ (Derivation ℂ A.carrier A.carrier)) :=
  automorphism_dimension U

open LawIsom
example {d : ℕ} {b c : Law d} {x : Entries d} (h : x ∈ space b c) :
    affineDim (space b c) = natDim (Module.finrank ℂ (variations b c x)) :=
  variation_dimension h

example {d : ℕ} {b c : Law d} {x : Entries d} (h : x ∈ space b c)
    (F : FirstOrder b c x) :
    ∃! D : lawDerivations b, firstOrderEquiv h D = F :=
  (firstOrderEquiv h).bijective.existsUnique F
end

section
open Recognition
-- Two closed classes with the same dimensions but different counts.
example : (Recognition.recover .classes .dimensions (3,26,10)).map
    (fun a ↦ a.solution.expand) = some [1,2,2,2] := by decide
example : (Recognition.recover .covers .dimensions (5,26,10)).map
    (fun a ↦ a.solution.expand) = some [1,2,2,1,1] := by decide
example : (Recognition.recover .classes .lengthAut (3003,1,15010)).map
    (·.solution) = some (.full 5 10) := by
  let r := Row.f1 5 10 (by decide) (by decide)
  have he : Recognition.recover .classes .lengthAut (3003,1,15010) = some (encode r) :=
    recover_row .classes .lengthAut r
  rw [he]
  rfl
example : Recognition.recover .classes .dimensions (3,26,11) = none := by decide
example : Recognition.recover .covers .lengthOrbit (7,0,0) =
    some (encode (Row.f1 6 1 (by decide) le_rfl)) := by
  let r := Row.f1 6 1 (by decide) le_rfl
  exact recover_row .covers .lengthOrbit r

open Recognition.Datum
example : Determines {vertices, law, aut} :=
  (determines_iff _).mpr (by simp [Sufficient])
example : ¬ Determines {length, law, aut, presentation} := by
  simp [determines_iff, Sufficient]
end

section
-- A simultaneous exchange, three independent exchanges and rigidity.
example : Symmetry.report? [1,2,3,2,1,1] =
    some ⟨2,[[("C*","R*"),("C+","R+"),("C0","R0")]]⟩ := by decide
example : Symmetry.report? [1,3,6,1,1] =
    some ⟨8,[[("S0","D1")],[("D0","T2")],[("T0","O2")]]⟩ := by decide
example : Symmetry.report? [1,3,2,2] = some ⟨1,[]⟩ := by decide
example : Symmetry.report? [1,4,2] = none := by decide
example : Symmetry.both? [1,2,2,1] [1,2,3,4,1,1] = some (2,0) := by decide
example : Symmetry.both? [1,3,6,1,1] [1,3,6,1,1] = some (8,8) := by decide
example : Symmetry.both? [1,2,2,2,2,1] [1,2,2,2,1,1,1,1] = some (0,0) := by decide
example : Nat.card (Classes [1,3,6,1,1] ≃o Classes [1,3,6,1,1]) = 8 :=
  Symmetry.size (Row.f12 2 le_rfl)
end

example : Symmetry.histogram 12 2 = 4 ∧ Symmetry.histogram 12 8 = 1 := by
  rw [Symmetry.twice,Symmetry.eightfold]
  decide
example : Symmetry.isoTotal 9 = (Symmetry.matching 9).card + 1 := by
  rw [Symmetry.iso_total]
  rfl
example {l : ℕ} (h : 13 ≤ l) :
    Symmetry.histogram l 1 + 4 = Length.num l := (Symmetry.stable_histogram h).1
example (l : ℕ) :
    Symmetry.isoTotal l = (Symmetry.matching l).card + Symmetry.correction l 11 :=
  Symmetry.iso_total l

example : BinaryForms.Exact.code 7 [2,3] = 1 := by decide
example : BinaryForms.Exact.code 13 [2,4] = 1 := by decide
example : SourceQuery.binaryExact? 13 [2,3] = some (.infinite 3) := by decide
example : SourceQuery.binaryExact? 7 [4] = none := by decide
example : SourceQuery.scalarExact? 7 [2,3,5] = some (.finite 1) := by decide
example : SourceQuery.scalarExact? 7 [2,3,6] = some .empty := by decide
example : SourceQuery.scalarExact? 7 [2,3,7] = some (.infinite 1) := by decide

open BinaryForms in
example {H : HF} (D : Diagram H 7) :
    ∃ t : Classes H ≃o Classes H, Function.Involutive t ∧ t (D.twoPoint 2) = D.twoPoint 3 := by
  obtain ⟨t,ht,hq⟩ := Common.involution D (by decide) (p := Equiv.swap 2 3) (.inr (.inl ⟨rfl,rfl⟩))
  exact ⟨t,ht,by rw [Common.labels_apply D D t (i := 2) (by unfold Valid; decide),hq,
    Equiv.swap_apply_left]⟩

open BinaryForms in
example {H : HF} (D : Diagram H 8) :
    ∃ t : Classes H ≃o Classes H, Function.Involutive t ∧ t (D.twoPoint 3) = D.twoPoint 4 := by
  obtain ⟨t,ht,hq⟩ := Common.involution D (by decide) (p := Equiv.swap 3 4) (.inr (.inr ⟨rfl,rfl⟩))
  exact ⟨t,ht,by rw [Common.labels_apply D D t (i := 3) (by unfold Valid; decide),hq,
    Equiv.swap_apply_left]⟩

open BinaryForms in
example (f : Classes (outputs 4) ≃o Classes (relations 4)) (x : Classes (outputs 4)) :
    orbitDimension (f x) = orbitDimension x + 63 := (Common.shifts (by decide) f x).2.2

open Terminal Terminal.Paired in
example {H K : HF} (h : Paired H K) (hlt : lastSize H < lastSize K)
    (f : Classes H ≃ Classes K) :
    (∃ a, derivations (f a) ≠ derivations a) ∧
    (∃ b, orbitDimension (f b) ≠ orbitDimension b) := by
  have hn := h.entries_iff.not.mpr hlt.ne
  constructor
  · by_contra! ha
    exact hn (h.recognition.mp ⟨f,Or.inl ha⟩)
  by_contra! hb
  exact hn (h.recognition.mp ⟨f,Or.inr hb⟩)

open Terminal Presentation in
example (x : Classes [1,4,10,1]) :
    fiberDimension x ≤ 15 ∧ 45 ≤ derivations x := by
  have h : Shape [1,4,10,1] 19 := shape (n := 4) (d := 3) (q := 1)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.projective_bound x,h.aut_bound x⟩

open Terminal in
example : ModalityAtLeast [1,4,10,1] 4 := by
  have h : Shape [1,4,10,1] 19 := shape (n := 4) (d := 3) (q := 1)
    (by decide) (by decide) (by decide) (by decide)
  exact h.deficit

open Terminal in
example : ModalityAtLeast [1,3,6,5] 17 := by
  have h : Shape [1,3,6,5] 5 := shape (n := 3) (d := 3) (q := 5)
    (by decide) (by decide) (by decide) (by decide)
  exact h.deficit

open Terminal in
example : ModalityExactly [1,3,3] 1 :=
  ((shape (n := 3) (d := 2) (q := 3) (r := 3)
    (by decide) (by decide) (by decide) (by decide)).one_iff).mpr (by decide)

open Terminal in
example : Nonempty (Fixed.pencils.Vertex ≃o Classes [1,3,4]) :=
  ((shape (n := 3) (d := 2) (q := 4) (r := 2)
    (by decide) (by decide) (by decide) (by decide)).order_iff).mpr (by decide)

open Terminal in
example : (Nat.card (Classes [1,2,3,3]),coverCount (Classes [1,2,3,3])) = (3,2) :=
  (shape (n := 2) (d := 3) (q := 3) (r := 1)
    (by decide) (by decide) (by decide) (by decide)).counts (by decide)

open Terminal Presentation in
example : ∃ a : Classes [1,3,4], IsTop a :=
  let h : Shape [1,3,4] 2 :=
    shape (n := 3) (d := 2) (q := 4) (by decide) (by decide) (by decide) (by decide)
  h.greatest_iff_finite.mpr (h.finite_iff.mpr (by decide))

open Terminal Presentation in
example : Dense (topLevel [1,4,10,1]) ∧
    Nonempty ({a : Classes [1,4,10,1] // IsMax a} ≃ ℂ) := by
  have h : Shape [1,4,10,1] 19 := shape (n := 4) (d := 3) (q := 1)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨topLevel_dense h.irreducible_classes,(h.continuum_maximal (by decide)).2⟩

open Terminal Parameters in
example (k : Subfield ℂ) [Countable k] :
    Nonempty ({a : Classes [1,3,6,5] // IsMax a ∧ count k a = 17} ≃ ℂ) := by
  have h : Shape [1,3,6,5] 5 := shape (n := 3) (d := 3) (q := 5)
    (by decide) (by decide) (by decide) (by decide)
  exact h.maximal_counts k (by decide) (by decide) (available_countable _ _)

open LongScalar LongScalar.Exact in
example (k K : Subfield ℂ) :
    Nonempty ((Projection.vertices k 2 5 ≃o Projection.vertices K 2 12) ≃ Bool) :=
  ⟨twoIsos (by decide) (by decide) k K⟩

open LongScalar LongScalar.Exact in
example (k : Subfield ℂ) (q : Projection.vertices k 7 11 ≃o Projection.vertices k 7 16) :
    q (power (by decide : 7+2 < 11) k 3) = power (by decide : 7+2 < 16) k 3 :=
  labels _ _ q (by decide) (by unfold Valid; decide)

open LongScalar LongScalar.Exact BinaryForms.Marked Cardinal in
example : #(Space 3 6 ≃o Space 3 9) = 2 ^ Cardinal.lift.{1} #ℂ :=
  full_cardinality (by decide : 3+2 < 6) (by decide : 3+2 < 9)

open LongScalar LongScalar.Exact BinaryForms.Marked in
example (q : Space 3 6 ≃o Space 3 9) (x : Space 3 6) :
    derivations (q x) = derivations x + 3 ∧
    orbitDimension (q x) = orbitDimension x + 102 :=
  (full_dimensions (by decide) (by decide) (by decide) q x).2

open Terminal Presentation in
example : maxFiber [1,4,10,1] = 15 := by
  have h : Shape [1,4,10,1] 19 := shape (n := 4) (d := 3) (q := 1)
    (by decide) (by decide) (by decide) (by decide)
  rw [h.peak]
  decide

open Terminal Presentation in
example : ∃ x : Classes [1,5,13], fiberDimension x = 24 := by
  have h : Shape [1,5,13] 2 := shape (n := 5) (d := 2) (q := 13)
    (by decide) (by decide) (by decide) (by decide)
  exact h.large_orbit (by decide)

open Terminal Presentation Parameters in
example (k : Subfield ℂ) [Countable k] (m : ℕ) :
    (∃ x ∈ topLevel [1,5,8], count k x = m) ↔ m ≤ 32 := by
  have h : Shape [1,5,8] 7 := shape (n := 5) (d := 2) (q := 8)
    (by decide) (by decide) (by decide) (by decide)
  rw [h.generic_counts,and_iff_left (available_countable k m)]
  rfl

open Terminal Presentation in
example (x : Classes [1,5,7]) (hx : x ∈ topLevel [1,5,7]) :
    derivations x = 36 ∧ orbitDimension x = 108 := by
  have h : Shape [1,5,7] 8 := shape (n := 5) (d := 2) (q := 7)
    (by decide) (by decide) (by decide) (by decide)
  exact h.peak_labels x hx

open Terminal Presentation in
example : ModalityExactly [1,2,3,4,5,3] 6 := by
  have h : Shape [1,2,3,4,5,3] 3 := shape (n := 2) (d := 5) (q := 3)
    (by decide) (by decide) (by decide) (by decide)
  exact h.binary_modality rfl

open Terminal Presentation Parameters in
example (k : Subfield ℂ) [Countable k] {U : Set (Classes [1,2,3,4,5,3])}
    (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ a ∈ topLevel _ ∩ U, Dense (classOrbit k a) ∧
      familyOrbits k (topLevel _ ∩ U) 6 = {classOrbit k a} := by
  have h : Shape [1,2,3,4,5,3] 3 := shape (n := 2) (d := 5) (q := 3)
    (by decide) (by decide) (by decide) (by decide)
  exact h.open_generic k hu hn (available_countable k _)

open Terminal Presentation Descent in
example (k : Subfield ℂ) {U : Set (Classes [1,4,8])}
    (hu : IsOpen U) (hn : U.Nonempty) :
    Nonempty (↥{a ∈ topLevel _ ∩ U | HasForm k a} ≃ k) ∧
    Nonempty (↥{a ∈ topLevel _ ∩ U | HasForm ℤ a} ≃ ℕ) := by
  have h : Shape [1,4,8] 2 := shape (n := 4) (d := 2) (q := 8)
    (by decide) (by decide) (by decide) (by decide)
  exact h.open_models k hu hn (by decide)

open Presentation Parameters in
example {H : HF} (k : Subfield ℂ) (a : Classes H) :
    familyDimension (classOrbit k a) = natDim (count k a + fiberDimension a) :=
  classOrbit_presentation k a

open Terminal Presentation in
example : ∃ a : Classes [1,2,3,2], fiberDimension a = 3 := by
  have h : Shape [1,2,3,2] 2 := shape (n := 2) (d := 3) (q := 2)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨a,ha⟩ := CubicPair.orbit h
  exact ⟨a,le_antisymm (h.projective_bound a) ha⟩

open Terminal in
example : ModalityExactly [1,2,3,2] 1 :=
  (shape (n := 2) (d := 3) (q := 2) (r := 2)
    (by decide) (by decide) (by decide) (by decide)).binary_modality rfl

open Terminal in
example : ModalityExactly [1,2,3,4,1] 1 :=
  (shape (n := 2) (d := 4) (q := 1) (r := 4)
    (by decide) (by decide) (by decide) (by decide)).binary_modality rfl

open Presentation Parameters in
example (k : Subfield ℂ) [Countable k] {H : HF} (a : Classes H) :
    ∃ p ∈ fiber a, idealRank k p = count k a + fiberDimension a :=
  maximal_rank k a

open Presentation Parameters in
example {H : HF} {a : Classes H} (k : Subfield ℂ) [Countable k]
    (hd : 0 < fiberDimension a) {U : Set (Space H)}
    (ho : IsOpen U) (hn : (fiber a ∩ U).Nonempty) :
    Nonempty (↥{p ∈ fiber a ∩ U | idealRank k p = count k a} ≃ k) ∧
    Nonempty (↥{p ∈ fiber a ∩ U | idealRank k p = count k a + 1} ≃ ℂ) :=
  ⟨minimum_count k hd ho hn, many_at_rank ho hn (by omega) (by omega) (available_countable k _)⟩

open Presentation in
example {k : Subfield ℂ} {H : HF} {a : Classes H} {w : QuotIndex H → Word H}
    (hw : (wordCoordinates a w).Nonempty) :
    Descent.HasForm k a ↔ ∃ z ∈ wordCoordinates a w, Set.range z ⊆ k :=
  form_iff_coordinates hw

open Terminal in
example : ModalityExactly [1,4,10,20,17] 291 := by
  have h : Shape [1,4,10,20,17] 18 :=
    shape (n := 4) (d := 4) (q := 17) (r := 18) (by decide) (by decide) (by decide) rfl
  exact h.high_degree (by decide) (by decide)

open Terminal in
example : ModalityExactly [1,5,15,35,69] 45 := by
  have h : Shape [1,5,15,35,69] 1 :=
    shape (n := 5) (d := 4) (q := 69) (r := 1) (by decide) (by decide) (by decide) rfl
  exact h.single_equation (by decide) rfl

open Terminal in
example : ModalityExactly [1,3,6,8] 8 := by
  have h : Shape [1,3,6,8] 2 :=
    shape (n := 3) (d := 3) (q := 8) (r := 2) (by decide) (by decide) (by decide) rfl
  exact h.cubic_restriction rfl (by decide) (by decide) (by decide)

open Terminal Presentation Parameters in
example (k : Subfield ℂ) (x : Classes [1,4,10,20,17]) (hx : x ∉ topLevel _) :
    count k x ≤ 255 := by
  have h : Shape [1,4,10,20,17] 18 :=
    shape (n := 4) (d := 4) (q := 17) (r := 18) (by decide) (by decide) (by decide) rfl
  exact h.off_top_count k hx

open Terminal in
example : ModalityExactly [1,5,15,35,35] 1201 := by
  have h : Shape [1,5,15,35,35] 35 :=
    shape (n := 5) (d := 4) (q := 35) (r := 35) (by decide) (by decide) (by decide) rfl
  exact h.degree_four_up (by decide)

open Terminal in
example : ModalityExactly [1,3,6,5] 17 := by
  have h : Shape [1,3,6,5] 5 :=
    shape (n := 3) (d := 3) (q := 5) (r := 5) (by decide) (by decide) (by decide) rfl
  exact h.cubic_planes rfl (by decide) (by decide)

open Terminal in
example : ModalityExactly [1,8,18] 261 := by
  have h : Shape [1,8,18] 18 :=
    shape (n := 8) (d := 2) (q := 18) (r := 18) (by decide) (by decide) (by decide) rfl
  exact h.many_quadrics rfl (by decide)

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,5,15,35,35]) :
    Dense (classOrbit k x) ↔ count k x = 1201 := by
  have h : Shape [1,5,15,35,35] 35 :=
    shape (n := 5) (d := 4) (q := 35) (r := 35) (by decide) (by decide) (by decide) rfl
  exact h.degree_four_dense (by decide) (by decide) k x

-- A single cubic relation, its dual, and a six-variable cubic.
open Terminal in
example : ModalityExactly [1,4,10,19] 4 := by
  have h : Shape [1,4,10,19] 1 :=
    shape (n := 4) (d := 3) (q := 19) (r := 1) (by decide) (by decide) (by decide) rfl
  exact h.cubic_modality rfl

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,4,10,1]) :
    Dense (classOrbit k x) ↔ count k x = 4 := by
  have h : Shape [1,4,10,1] 19 :=
    shape (n := 4) (d := 3) (q := 1) (r := 19) (by decide) (by decide) (by decide) rfl
  exact h.cubic_large_dense rfl (by decide) k x

open Terminal in
example : ModalityExactly [1,6,21,1] 20 := by
  have h : Shape [1,6,21,1] 55 :=
    shape (n := 6) (d := 3) (q := 1) (r := 55) (by decide) (by decide) (by decide) rfl
  exact h.degree_three_up (by decide)

open Terminal.Cubic Module in
example {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Module.End ℂ V) (h : finrank ℂ V = 6) (hm : ¬ HasPlane A 3) :
    ∃ t, 4 ≤ finrank ℂ (A.eigenspace t) := by
  obtain ⟨t,ht⟩ := missing_plane (by omega) hm
  exact ⟨t,by omega⟩

-- Plane cubics and the binary cubic pencil from the matrix estimate alone.
open Terminal in
example : ModalityExactly [1,3,6,1] 1 := by
  have h : Shape [1,3,6,1] 9 :=
    shape (n := 3) (d := 3) (q := 1) (r := 9) (by decide) (by decide) (by decide) rfl
  exact h.higher_formula (by decide)

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,3,6,9]) :
    Dense (classOrbit k x) ↔ count k x = 1 := by
  have h : Shape [1,3,6,9] 1 :=
    shape (n := 3) (d := 3) (q := 9) (r := 1) (by decide) (by decide) (by decide) rfl
  exact h.higher_dense (by decide) (by decide) k x

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,2,3,2]) :
    Dense (classOrbit k x) ↔ count k x = 1 := by
  have h : Shape [1,2,3,2] 2 :=
    shape (n := 2) (d := 3) (q := 2) (r := 2) (by decide) (by decide) (by decide) rfl
  exact h.higher_dense (by decide) (by decide) k x

-- Terminal formula, including the two sides of a pencil in five letters.
open Terminal in
example : ModalityExactly [1,5,2] 2 ∧ ModalityExactly [1,5,13] 2 := by
  have hl : Shape [1,5,2] 13 :=
    shape (n := 5) (d := 2) (q := 2) (r := 13) (by decide) (by decide) (by decide) rfl
  have hr : Shape [1,5,13] 2 :=
    shape (n := 5) (d := 2) (q := 13) (r := 2) (by decide) (by decide) (by decide) rfl
  exact ⟨hl.formula,hr.formula⟩

open Terminal Parameters in
example (k : Subfield ℂ) {U : Set (Classes [1,4,3])} (hu : IsOpen U) (hn : U.Nonempty) (m : ℕ) :
    (∃ x ∈ U, count k x = m) ↔ m ≤ 6 ∧ Available k m := by
  have h : Shape [1,4,3] 7 :=
    shape (n := 4) (d := 2) (q := 3) (r := 7) (by decide) (by decide) (by decide) rfl
  exact h.all_open_counts k hu hn m

open Terminal in
example : ModalityExactly [1,6,10] 75 := by
  have h : Shape [1,6,10] 11 :=
    shape (n := 6) (d := 2) (q := 10) (r := 11) (by decide) (by decide) (by decide) rfl
  exact h.formula

-- Both formerly separate quadratic upper bounds via linear operators.
open Terminal in
example : ModalityExactly [1,4,2] 1 ∧ ModalityExactly [1,4,8] 1 := by
  have h₁ : Shape [1,4,2] 8 :=
    shape (n := 4) (d := 2) (q := 2) (r := 8) (by decide) (by decide) (by decide) rfl
  have h₂ : Shape [1,4,8] 2 :=
    shape (n := 4) (d := 2) (q := 8) (r := 2) (by decide) (by decide) (by decide) rfl
  exact ⟨h₁.direct_formula,h₂.direct_formula⟩

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,3,3]) :
    Dense (classOrbit k x) ↔ count k x = 1 := by
  have h : Shape [1,3,3] 3 :=
    shape (n := 3) (d := 2) (q := 3) (r := 3) (by decide) (by decide) (by decide) rfl
  exact h.saving_dense (h.net_test (by decide) rfl rfl rfl) k x

open Terminal Parameters in
example (k : Subfield ℂ) (x : Classes [1,5,13]) :
    Dense (classOrbit k x) ↔ count k x = 2 := by
  have h : Shape [1,5,13] 2 :=
    shape (n := 5) (d := 2) (q := 13) (r := 2) (by decide) (by decide) (by decide) rfl
  exact h.saving_dense (h.pencil_strict (by decide) (by decide) (by decide)) k x

-- Strict boundary and a unique maximizing stratum at positive modality.
open Terminal Presentation Parameters in
example (k : Subfield ℂ) (x : Classes [1,4,2]) :
    (Dense (classOrbit k x) ↔ count k x = 1) ∧
      ((topLevel [1,4,2])ᶜ).Finite := by
  have h : Shape [1,4,2] 8 :=
    shape (n := 4) (d := 2) (q := 2) (r := 8) (by decide) (by decide) (by decide) rfl
  exact ⟨h.full_dense (by decide) k x,h.smaller_finite (by decide)⟩

open Terminal in
example (j : ℕ) :
    natDim (j+1) ≤ lawDim (Xstratum [1,4,8] j) ↔ j = 111 := by
  have h : Shape [1,4,8] 2 :=
    shape (n := 4) (d := 2) (q := 8) (r := 2) (by decide) (by decide) (by decide) rfl
  exact h.unique_stratum (by decide) j

-- The ternary net. Only finitely many exceptional vertices remain.
open Terminal CofiniteDiagram in
example : (exceptional (Classes [1,3,3])).Finite ∧
    ∀ b : Classes [1,3,3], {a | Arrow a b}.Infinite ↔
      b ∈ common (Classes [1,3,3]) ∧ ∀ c ∈ common (Classes [1,3,3]), ¬ b < c := by
  have h : Shape [1,3,3] 3 :=
    shape (n := 3) (d := 2) (q := 3) (r := 3) (by decide) (by decide) (by decide) rfl
  exact ⟨h.finite_exceptional (by decide),h.one_incoming (by decide)⟩

open Terminal Cardinal in
example : #(Classes [1,3,6,1] ≃ₜ Classes [1,3,6,1]) = 2 ^ Cardinal.lift.{1} #ℂ := by
  have h : Shape [1,3,6,1] 9 :=
    shape (n := 3) (d := 3) (q := 1) (r := 9) (by decide) (by decide) (by decide) rfl
  exact h.one_homeomorphisms (by decide) h (by decide) (Homeomorph.refl _)

-- Elementary subdiagrams and finite tests on the four-letter pencil.
open BinaryForms Terminal in
example (S : Set (Classes [1,4,2])) :
    (subdiagram S).IsElementary ↔ S.Infinite ∧ (Shape.regular [1,4,2])ᶜ ⊆ S := by
  have h : Shape [1,4,2] 8 :=
    shape (n := 4) (d := 2) (q := 2) (r := 8) (by decide) (by decide) (by decide) rfl
  exact h.elementary_iff (by decide)

open BinaryForms Terminal Diagrams in
example (m : ℕ) :
    ∃ S : Set (Classes [1,4,8]), S.Finite ∧ IsLowerSet S ∧
      S.ncard = (Shape.regular [1,4,8])ᶜ.ncard + m ∧
      ∀ p : language.Sentence, depth p ≤ m →
        (p.Realize (Classes [1,4,8]) ↔ p.Realize (subdiagram S)) := by
  have h : Shape [1,4,8] 2 :=
    shape (n := 4) (d := 2) (q := 8) (r := 2) (by decide) (by decide) (by decide) rfl
  obtain ⟨S,hf,hl,_,he,_,hs⟩ := h.finite_sample (by decide) ⊥ m
  exact ⟨S,hf,hl,he,hs⟩

open TerminalQuartic in
example : panel false 3 = [.pure,.triple,.double,.regular (some (-27/64)),
    .regular (some 0),.regular (some 1)] := by rfl

open TerminalQuartic in
example (m : ℕ) :
    TestsPanel diagram false (m+2) (panelSet diagram false (m+2)) ∧
    TestsPanel Relation.diagram true m (panelSet Relation.diagram true m) :=
  ⟨(both_panels false _).1,(both_panels true _).2.1⟩

-- The compressed report agrees with the expanded profile.
open Terminal.Query in
example (n d q : ℕ) :
    read (Terminal.profile n d q) = ask n d q := agreement _ _ _

open Terminal.Query in
example : ask 3 2 4 = some ⟨3,2,4,2,8,0,8,36,13,some (8,9)⟩ := by decide

open Terminal.Query in
example : read [1,4,8] = some ⟨4,2,8,2,13,1,15,111,33,none⟩ := by decide

open Terminal.Query in
example : ask 5 3 2 = some ⟨5,3,2,33,23,42,24,398,86,none⟩ := by decide

-- Distinct quadratic weights in any embedding dimension.
open Terminal Quadrics Flow Parameters Module in
example {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
    (k : Subfield ℂ) (T : Square (embDim H)) {t s : ℂ} (he : t ≠ s) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      finrank ℂ ((induced h T).eigenspace s) ≤ (embDim H)^2 + 2 :=
  distinct_cost hd h k T he

-- The uniform argument also covers the first positive quadratic pencil.
open Terminal in
example : ModalityExactly [1,4,2] 1 := by
  have h : Shape [1,4,2] 8 :=
    shape (n := 4) (d := 2) (q := 2) (r := 8) (by decide) (by decide) (by decide) rfl
  exact h.uniform_positive (by decide)

open Terminal Quadrics Flow Parameters Module in
example {H : HF} (hd : lastDegree H = 2) (h : 2 ≤ lastDegree H)
    (k : Subfield ℂ) (T : Square (embDim H)) (t s : ℂ) :
    trSize k (Flow.entries T) + finrank ℂ ((induced h T).eigenspace t) +
      remainder (induced h T) t s ≤ (embDim H)^2 + if t = s then 1 else 2 :=
  two_drops hd h k T t s

-- Only the matching branch lies immediately below the given parameter.
open BinaryPencil in
example : Arrow (diagram (.regular (some 1))) (diagram .plus) ∧
    ¬ Arrow (diagram (.regular (some 1))) (diagram .minus) := by
  simp [covers,show (1 : ℂ) ≠ -1 by norm_num]

open BinaryPencil in
example (k : Subfield ℂ) (t : ℂ) :
    Descent.HasForm k (diagram (.regular (some t))) ↔ t ∈ k :=
  hasForm_iff k _

open BinaryPencil in
example : (Label.regular (some (3/2))).entries = ⟨24,-6,-288,72⟩ := by decide +kernel

example (a : Classes [1,2,3,2]) :
    Descent.HasForm ℤ a ↔ ∃! l : BinaryPencil.Label, l.table.Represents a :=
  BinaryPencil.integral_labels a

-- The parameter s = 27/64 gives a rational quartic without a real pencil above it.
open BinaryPencil in
example :
    let U := TerminalQuartic.diagram (.regular (some (27/64)))
    Descent.HasForm ℤ U ∧ ∀ X, project X = U → ¬ Descent.HasForm ℝ X := real_obstruction

open BinaryPencil in
example (X Y : Classes [1,2,3,2]) :
    Arrow (project X) (project Y) ↔ Arrow X Y ∨ Arrow (pair.dual X) Y :=
  quotient_arrows

open BinaryPencil in
example (U : Set (Classes [1,2,3,2])) (ho : IsOpen U) : IsOpen (project '' U) :=
  open_project U ho

open BinaryPencil in
example {x : Input} {l : Label} (h : x.classify = some l) :
    HasRows (diagram l.vertex).out.val x.r.cast x.s.cast ∧
      x.quartic.classify = some l.quartic :=
  ⟨Input.classify_iff.mp h,Input.quartic_correct h⟩

-- One cubic relation and one cubic output have the same labels.
open TernaryCubic in
example (S : PlaneCubic.Sym 3) (h : ∃ x, S.T x x x ≠ 0) :
    ∃! v : Vertex, Describes S v := unique_normal_form S h

example : Nonempty (TernaryCubic.Vertex ≃ Classes [1,3,6,9]) := ⟨TernaryCubic.classes⟩
example : Nonempty (TernaryCubic.Vertex ≃ Classes [1,3,6,1]) := ⟨TernaryCubic.outputs⟩

open TernaryCubic in
example : Nat.card {a : Classes [1,3,6,1] // ¬Smooth (outputs.symm a).form} = 8 :=
  singular_classes outputs

open TernaryCubic in
example (t s : Option ℂ) (e : Equivalent (Vertex.regular t).form (Vertex.regular s).form) :
    t = s := Vertex.regular.inj (separate e)

open TernaryCubic in
example {s t : Option ℂ} (h : outputs (.regular t) ≤ outputs (.regular s)) : t = s := by
  simpa [Vertex.key] using specialization_key (output_le.mp h)

open TernaryCubic in
example (t : Option ℂ) :
    Arrow (dualDiagram (.regular t)) (dualDiagram .secant) ↔ t = nodal := by
  rw [dual_covers]; simp [Edge,level,Vertex.key,eq_comm]

open TernaryCubic in
example {v w : Vertex} (h : v.key = none) (e : level v < level w) :
    diagram v < diagram w := diagram.strictMono (strict_iff.mpr ⟨e,.inl h⟩)

open TernaryCubic in
example (v : Vertex) : v ∈ CofiniteDiagram.typical Vertex ↔ Smooth v.form :=
  typical_iff_smooth v

open TernaryCubic in
example : (Terminal.Shape.regular [1,3,6,1])ᶜ.ncard = 8 := outputsPanel.count

section PlaneCubicRecovery

open TernaryCubic TernaryCubic.Input

example (v : TernaryCubic.Vertex) : Descent.HasForm ℤ (dualDiagram v) ↔
    ∃ l : Input.Label, l.vertex = v :=
  (integral v).2.trans (Input.Label.exists_iff v).symm

example (l : Input.Label) : classify l.model = some l := l.readback

example (c : Data ℚ) (l : Input.Label) :
    classify c = some l ↔
    ∃ h : equation c ≠ 0, polarPair.dual (relShape.point h) = dualDiagram l.vertex :=
  dual_classify_iff l

example (l m : Input.Label) :
    l.specializes m = true ↔ diagram m.vertex ≤ diagram l.vertex :=
  l.specializes_correct relationsPanel m

end PlaneCubicRecovery

section PlaneCubicTables

open TernaryCubic TernaryCubic.Input

example (c : Data ℚ) (h : c ≠ 0) (l : Input.Label) :
    classify c = some l ↔ (relations c).Represents (diagram l.vertex) :=
  (tables_iff h).1

example (a : Classes outH) :
    Descent.HasForm ℤ a ↔ ∃! l : Input.Label, (Input.outputs l.model).Represents a :=
  Input.Label.all_outputs a

end PlaneCubicTables

section OptimalTests

open Terminal Diagrams

example {H : HF} {r n : ℕ} (h : Shape H r) (hp : r * lastSize H = embDim H ^ 2)
    (hs : Shape.smallLevels H n) (ht : (Shape.exceptionalTop H).ncard + 2 ≤ n) :
    IsLeast {k : ℕ | ∃ S : Set (Classes H), S.Finite ∧ Tests S n ∧ S.ncard = k}
      (Shape.minimum H n) :=
  h.minimum_depth hp hs ht

end OptimalTests

section PlaneSamples

open TernaryCubic Diagrams

example {H : HF} (P : Panel H) {S : Set (Classes H)} (hf : S.Finite)
    {m : ℕ} (hm : 2 ≤ m) :
    Tests S m ↔ P.labels '' (singularSet : Set Vertex) ⊆ S ∧ m + 7 ≤ S.ncard :=
  P.tests_iff hf hm

example : Input.sizeFor 3 = 10 := rfl

end PlaneSamples

section PencilSamples

open BinaryPencil Diagrams

example {S : Set (Classes H)} : Tests S 2 ↔ diagram '' six ⊆ S :=
  tests_two_iff

example : Sample.sizeFor 2 = 6 := rfl
example : Sample.sizeFor 3 = 8 := rfl

end PencilSamples

section CubicExamples

example : TernaryCubic.Input.panelSize false 2 = 9 := rfl
example : TernaryCubic.Input.panelSize true 2 = 10 := rfl
example : BinaryPencil.Sample.panelSize false 2 = 6 := rfl
example : BinaryPencil.Sample.panelSize true 2 = 8 := rfl

example (n : ℕ) (marks : Bool) :
    (TernaryCubic.Input.panel marks n).length = TernaryCubic.Input.panelSize marks n :=
  (TernaryCubic.Input.panel_size marks n).2

end CubicExamples

section QuadraticTensor

open SymSq

example {n q : ℕ} {A B : Projection n q} {a b : Classes [1,n,q]}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) :
    a = b ↔ ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (u v : Vec n ≃ₗ[ℂ] Vec n),
      ∀ x y, w (tensor A x y) = tensor B (u x) (v y) :=
  class_tensor ha hb

end QuadraticTensor

section QuadraticOperator

open SymSq Congruence

example {n q : ℕ} {A B : Projection n q} {a b : Classes [1,n,q]} {l : Module.Dual ℂ (Vec q)}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (k : Regular (tensor B) l) :
    a = b ↔ ∃ (w : Vec q ≃ₗ[ℂ] Vec q) (h : Regular (tensor A) (w.dualMap l))
      (u : Vec n ≃ₗ[ℂ] Vec n), Intertwines h k u :=
  regular_classes ha hb k

end QuadraticOperator

section OperatorPencils

open SymSq Congruence RegularPencil

example {n : ℕ} {A B : Projection n 2} {x y : Classes [1,n,2]}
    (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    x = y ↔ ProjectiveSimilarity (op h) (op k) :=
  class_iff hx hy h k

end OperatorPencils

section CompatibleExtension

open Module LinearLift

example {n m : ℕ} {A B : Vec n →ₗ[ℂ] Vec m} (ha : Function.Surjective A)
    (hb : Function.Surjective B) {M : Submodule ℂ (Vec n)} {j : M →ₗ[ℂ] Vec n}
    (hj : Function.Injective j) (he : ∀ x : M, B (j x) = A x) :
    ∃ g : Vec n ≃ₗ[ℂ] Vec n, Lifts A B j g.toLinearMap :=
  LinearLift.extend rfl ha hb hj he

end CompatibleExtension

section OperatorRanks

open Module Operator

example {n : ℕ} {T S : End ℂ (Vec n)}
    (h : ∀ (t : ℂ) (j : ℕ), 1 ≤ j → j ≤ n → ranks T t j = ranks S t j) :
    ∃ u : Vec n ≃ₗ[ℂ] Vec n, ∀ x, u (T x) = S (u x) :=
  (similar_iff (T := T) (S := S)).mpr ⟨rfl,by simpa [Vec] using h⟩

end OperatorRanks

section RankPencils

open SymSq Congruence RegularPencil

example {A B : Projection 4 2} {x y : Classes [1,4,2]}
    (hx : law A ∈ orbit x) (hy : law B ∈ orbit y)
    (h : Regular (tensor A) first) (k : Regular (tensor B) first) :
    x = y ↔ ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧ ∀ (r s : ℂ) (j : ℕ), 1 ≤ j → j ≤ 4 →
      powerRank (op h) (r*a+s*c) (r*b+s*d) j = powerRank (op k) r s j :=
  all_powers_iff hx hy h k

end RankPencils

section FiveMembers

open SingularPencil Module

example (A B : (Vec 4) →ₗ[ℂ] Dual ℂ (Vec 4)) (hs : ∀ x y, A x y = A y x)
    (ht : ∀ x y, B x y = B y x) {u : Fin 5 → ℂ} (h : Function.Injective u) :
    AllSingular A B ↔ ∀ i, ∃ x : Vec 4, x ≠ 0 ∧ A x = u i • B x :=
  five_iff hs ht (by simp [Vec]) h

end FiveMembers

section SingularFrame

open SingularPencil Module

example {A B : Vec 4 →ₗ[ℂ] Dual ℂ (Vec 4)} {x y e z : Vec 4}
    (h : Frame A B x y e) (he : Essential A B) (hn : z ≠ 0) (hz : coord A B x e z = 0) :
    values A B z z ≠ 0 :=
  h.active_value (by simp [Vec]) he hn hz

end SingularFrame

section SingularShear

open SingularPencil

example (f : ℂ) :
    ∃ w : Pair ℂ ≃ₗ[ℂ] Pair ℂ,
      ∀ x y, w (fourForm ![1,f] x y) = fourForm (standard ℂ) (move w x) (move w y) := by
  obtain ⟨w,_,_,h⟩ := shear f
  exact ⟨w,h⟩

end SingularShear

section SingularPoint

open SymSq SingularPencil SingularPencil.FourVariables

example (c : Classes [1,4,2]) :
    c = point ↔ ∃ A : Projection 4 2, law A ∈ orbit c ∧ Singular A ∧
      Function.Injective (tensor A) := point_iff c

end SingularPoint

section Restriction

open SymSq

example {A : Projection 4 2} {B : Projection 3 2} {C : Projection 4 2}
    (h : Restricts A B) (k : Restricts B C) : Degenerates (law A) (law C) :=
  (h.trans k).degenerates

end Restriction

section ExtraGenerator

open SymSq

example (c : Classes [1,4,2]) :
    c ∈ Set.range (adjoin (n := 3) (by decide) (by decide) (by decide)) ↔
      activeDim c ≤ 3 :=
  adjoin_range (by decide) (by decide) (by decide) c

end ExtraGenerator

example : IsLowerSet (SingularPencil.locus 4) := SingularPencil.lower 4

section SingularClasses

open SingularPencil.FourVariables

example : old 1 < point :=
  lt_of_le_of_ne second_below fun h ↦ essential_not_le _ h.ge

end SingularClasses

section SingularRestrictions

open SingularPencil.FourVariables

example : ¬old 0 ≤ point ∧ ¬point ≤ old 0 :=
  ⟨first_excluded,essential_not_le _⟩

end SingularRestrictions

section SingularDiagram

open SingularPencil SingularPencil.FourVariables

example : Nat.card (locus 4) = 9 ∧ coverCount dualLocus = 10 := ⟨counts.1,counts.2.2.2⟩

example : Arrow (dualDiagram (nine.enum 0)).val (dualDiagram (nine.enum 2)).val :=
  (dual_arrow_iff _ _).mpr (by decide)

end SingularDiagram

example (T : Module.End ℂ (Vec 4)) :
    ∃ L : Segre.Blocks ℂ, Segre.Records T L :=
  Segre.record T

example {T S : Module.End ℂ (Vec 4)} {L M : Segre.Blocks ℂ}
    (h : Segre.Records T L) (k : Segre.Records S M) :
    RegularPencil.ProjectiveSimilarity T S ↔ Segre.Match L M :=
  h.projective_iff k

example (t : ℂ) : Segre.Records (Segre.jordan t 4) [(t,4)] :=
  Segre.jordan_record _ (by decide)

example (T : Module.End ℂ (Vec 4)) : Segre.Admits T :=
  Segre.admits T

example : ∃ x : Classes [1,4,2], Segre.Represents [(0,4)] x := by
  apply (Segre.admissible_iff (L := [(0,4)]) (n := 4) rfl).mp
  refine ⟨by simp,fun t ↦ ?_⟩
  simp only [Segre.profile_cons,Segre.size_cons,Segre.profile_nil,Segre.size_nil]
  split <;> decide

example (d e : Segre.Lists 4) :
    Segre.typeOf d = Segre.typeOf e ↔ Segre.Match d.val e.val :=
  Segre.same_type d e

example {L M : Segre.Blocks ℂ} (h : Segre.Match L M) :
    Segre.score L = Segre.score M := h.score_eq

example : Function.Injective Segre.Four.discrete := Segre.Four.discrete_injective

example (d : Segre.Lists 4) :
    Segre.Four.Classified d.val ∨ Segre.Four.Distinct d.val :=
  Segre.Four.exhaustive d.property.1 d.property.2

example {u : Vec 4} (h : Function.Injective u) (i : Fin 12) :
    Segre.Four.simple h ≠ Segre.Four.discrete i :=
  Segre.Four.simple_ne h i

example : Function.Injective Segre.Four.generic := Segre.Four.generic_injective

example : Nat.card ↥((Set.range Segre.Four.generic)ᶜ) = 21 :=
  Segre.Four.counts.1

example {n : ℕ} {T : Module.End ℂ (Vec n)} {L : Segre.Blocks ℂ}
    (h : Segre.Records T L) (r s : ℂ) :
    LinearMap.det (RegularPencil.line T r s) = Segre.product L r s :=
  h.determinant r s

example {n q : ℕ} {x y : Classes [1,n,q]} {B : SymSq.Projection n q}
    {P : Law (n+q) → ℂ} (h : y ≤ x) (hb : SymSq.law B ∈ orbit y)
    (hp : PolyOn lawCoordinates P)
    (hz : ∀ C : SymSq.Projection n q, SymSq.law C ∈ orbit x → P (SymSq.law C) = 0) :
    P (SymSq.law B) = 0 := Segre.class_test h hb hp hz

example {n : ℕ} {L M : Segre.Blocks ℂ} {u : Vec n}
    (h : Segre.Roots L u) (he : Segre.Match L M) :
    ∃ v ∈ BinaryForms.images u, Segre.Roots M v := h.transform he

example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) {u v : Vec n}
    (hn : 2 ≤ n) : D.map v ≤ D.map u ↔
    BinaryForms.Limit (BinaryForms.elementary '' BinaryForms.images u)
      (BinaryForms.elementary v) := Segre.coefficients_iff D hn

open Segre.Four in
example (t : Segre.Four.Parameter) : ¬discrete 2 ≤ generic t := fun h ↦
  (show ¬(kind 2 = 0 ∨ kind 2 = 1) by decide) (generic_test h)

example : Segre.Five.left.classOf ≠ Segre.Five.right.classOf :=
  Segre.Five.collision.2.2

open Segre.Four in
example (a b : ℂ) : Template [(a,3),(b,1)] (chain31 a b) := chains31 a b

open Segre.Four in
example {P : SymSq.Projection 4 2} (h : Fits P [(0,2),(1,1),(1,1)]) :
    SymSq.law P ∈ orbit (discrete 6) := h.row6 zero_ne_one

example {F : ℂ → SymSq.Projection 4 2} (h : SymSq.Arc F) :
    PolynomialCurve (fun t ↦ SymSq.law (F t)) := h.poly

open Segre.Four in
example (a : ℂ) : Segre.Records (piece a 0 1) [(a,2)] := piece_block a one_ne_zero

open Segre.Four in
example : Fits (twin 0 0 1 1 0 0) [(0,2),(1,1),(1,1)] :=
  twin_fits (piece_block 0 one_ne_zero) (piece_scalar 1)

example : Segre.Four.discrete 11 ≤ Segre.Four.discrete 10 := Segre.Four.splitTen

example : Segre.Four.discrete 10 ≤ Segre.Four.discrete 8 := Segre.Four.mergeEight

open Segre.Four in
example (A B : Gram ℂ) (x y : Vec 4) :
    SymSq.tensor (pencil A B) x y = ![A.form x y,B.form x y] :=
  tensor_pencil A B x y

open Segre.Four in
example (d : ℂ) : Fits (tri 0 0 1 d) [(0,2),(1,1),(d,1)] := tri_double one_ne_zero d

example : Segre.Four.discrete 7 ≤ Segre.Four.discrete 5 := Segre.Four.merge57

example (s : Segre.Four.Parameter) : Segre.Four.discrete 1 ≤ Segre.Four.generic s :=
  Segre.Four.generic_to_one s

example : Segre.Four.discrete 4 ≤ Segre.Four.discrete 2 := Segre.Four.merge24

example : Segre.Four.discrete 5 ≤ Segre.Four.discrete 1 := Segre.Four.split15

example : Segre.Four.discrete 7 ≤ Segre.Four.discrete 4 := Segre.Four.split47

example : Segre.Four.discrete 10 ≤ Segre.Four.discrete 7 := Segre.Four.splitSeven

open Segre.Four in
example : singularPoint 0 ≤ discrete 7 := seven_D

open Segre.Four in
example {i : Fin 8} {x : Classes [1,4,2]} {A : SymSq.Projection 4 2}
    {B : SymSq.Projection 3 2} (ha : SymSq.law A ∈ orbit x)
    (hb : SymSq.law B ∈ orbit (Pencils.outputDiagram (Fixed.pencils.enum i))) :
    SingularPencil.FourVariables.old i ≤ x ↔ SymSq.Restricts A B := section_iff ha hb

open Segre.Four in
example : SingularPencil.FourVariables.old 0 ≤ discrete 8 := eight_open

open Segre.Four in
example : SingularPencil.FourVariables.old 2 ≤ discrete 11 := eleven_third

open Segre.Four in
example : coverCount coreOrder.Vertex = 33 := core_counts.2

open Segre.Four in
example {i j : Fin 21} (h : Under i j) : fixed i ≤ fixed j := core_le h

open Segre.Four in
example (t : Segre.Four.Parameter) : Arrow (generic t) (discrete 1) := generic_arrow.mpr rfl

open Segre.Four in
example (h : Separated) (i j : Fin 21) : fixed i ≤ fixed j ↔ Under i j := separated_iff.mp h i j

open Segre.Four in
example : ¬SingularPencil.FourVariables.old 5 ≤ discrete 9 := nine_excludes

open Segre.Four in
example (M : Mat) : (M.submatrix Fin.succ Fin.succ).det = M.adjugate 0 0 := minor_zero M

open Segre.Four in
example : ¬SingularPencil.FourVariables.old 0 ≤ discrete 10 := ten_excludes

open Segre.Four in
example {n : ℕ} (p : Fin n → Fin 4 × Fin 4) (q : Fin n → ℂ × ℂ) :
    PolyOn lawCoordinates (fun z ↦ (grid p q (member4 z)).det) := grid_poly p q

open Segre.Four in
example (C : Matrix (Fin 4) (Fin 3) ℂ) (D : Matrix (Fin 3) (Fin 4) ℂ) :
    (C * D).det = 0 := short_factor (by decide) C D

open Segre.Four in
example : Adjugates (repeatedMatrix 1) 2 := eight_span

open Segre.Four in
example : ¬discrete 4 ≤ discrete 3 := three_excludes

open Segre.Four in
example : coverCount (Set.Iic (discrete 0)) = 33 := fixed_counts.2

open Segre.Four in
example (u v : Segre.Four.Vertex) :
    Arrow (Segre.Four.dualDiagram u) (Segre.Four.dualDiagram v) ↔ Segre.Four.Edge u v :=
  Segre.Four.dual_covers u v

open Segre.Four in
example (x : Segre.RegularClasses 4) : HasDet x.val (determinant x) := determinant_spec x

open Segre.Four in
example {x : Classes [1,4,2]} {v : TerminalQuartic.Vertex} (h : HasDet x v) :
    x ≤ cyclic v := h.greatest

open Segre.Four in
example (x : Segre.RegularClasses 4) (w : TerminalQuartic.Vertex) :
    determinant x ≤ w ↔ x ≤ liftQuartic w := connection x w

open SymSq in
example {n q : ℕ} {A : Projection n q} (h : Function.Surjective A) (T : OrbitParam.Endom n) :
    T ∈ stabilizer (LinearMap.ker A) ↔
      ∃ S : OrbitParam.Endom q, ∀ x y, S (tensor A x y) = tensor A (T x) y + tensor A x (T y) :=
  stabilizer_iff_tensor h T

open SymSq in
example {m n q : ℕ} (A : Projection n q) {f : Vec m →ₗ[ℂ] Vec n}
    {g : Vec n →ₗ[ℂ] Vec m} (h : ∀ x, f (g x) = x) :
    Function.Surjective (variations A f g) := variations_surj A h

open SymSq in
example (a : Classes [1,3,2]) :
    Presentation.fiberDimension (adjoin (m := 4) (by decide) (by decide) (by decide) a) =
      Presentation.fiberDimension a + activeDim a := by
  rw [adjoin_dimension,show 4 - 3 = 1 by decide,one_mul]

open Pencils in
example : active 5 = 3 ∧ active 6 = 2 := ⟨active_five,active_six⟩

open Segre.Four in
example : Presentation.fiberDimension (discrete 9) ≤ 11 := nine_bound

open Segre.Four in
example (i : Fin 21) : Presentation.fiberDimension (fixed i) = fixedDim i :=
  fixed_dimension i

open Segre.Four in
example (v : Segre.Four.Vertex) : orbitDimension (dualDiagram v) = 96 + dimension v :=
  (Segre.Four.law_dimensions v).2.2.1

open Segre.Four in
example : Nat.card (greaterDrops [1,4,2]) = 4 ∧ Nat.card (greaterDrops [1,4,8]) = 4 :=
  drop_counts

open Symmetry in
example {n : ℕ} (D : SmallOrder n)
    (h : ∀ i j, idealScore D i = idealScore D j → i = j) : Rigid D.Vertex :=
  idealScore_rigid h

open Segre.Four in
example : Symmetry.Rigid coreOrder.Vertex := core_rigid

open Segre.Four in
example : Nat.card (CofiniteDiagram.common (Classes [1,4,2])) = 16 := lower_counts.1

open Segre.Four in
example (e : SelfIso) (i : Fin 21) : e (fixed i) = fixed i := fixed_by e i

open Segre.Four in
example (e : Identification) (x : Classes [1,4,2]) :
    derivations (e x) = derivations x + 24 := (shifts e x).2.2

open Diagrams in
example (j : ℕ) (d : Fin 5 → ℕ) (b : Fin 5 → Prop) :
    depth (profileTest j d b) ≤ 2 := depth_profileTest j d b

open Diagrams in
example {H : HF} {S : Set (Classes H)} (h : Tests S 2) (x : Classes H) (d : Fin 5 → ℕ) :
    ∃ y ∈ S, orbitDimension y = orbitDimension x ∧ probes d S y = probes d Set.univ x :=
  h.probes le_rfl d x

open Segre.Four in
example {H : HF} (P : Panel H) : P.fixedSet.ncard = 21 := P.count

open Segre.Four in
example (t : Segre.Four.Parameter) :
    Diagrams.probes (testLabels [1,4,2]) Set.univ (outputPanel.labels (.moving t)) 3 :=
  (outputPanel.distinguish t).1

open Segre.Four in
example {H : HF} (P : Panel H) {S : Set (Classes H)} (h : Diagrams.Tests S 2) :
    P.fixedSet ⊆ S := P.fixed_required h le_rfl

open Segre.Four in
example {S : Set (Classes [1,4,8])} (hf : S.Finite) :
    Diagrams.Tests S 2 ↔ relationPanel.fixedSet ⊆ S ∧ 22 ≤ S.ncard :=
  relationPanel.tests_iff hf le_rfl

open Segre.Four in
example : Diagrams.Tests outputPanel.thin 1 ∧ outputPanel.thin.ncard = 11 :=
  outputPanel.thin_optimal.2

open Segre.Four in
example (t : Segre.Four.Parameter) : (Set.Iic (relationPanel.labels (.moving t))).ncard = 17 :=
  relationPanel.moving_ideal t

open Segre.Four in
example {k : ℕ} {d : Fin k → ℕ} (h : complete d) : 5 ≤ k := by
  simpa using five_needed h

open Segre.Four in
example : outputPanel.recognizes levels :=
  (outputPanel.recognizes_iff _).mpr (complete_iff.mp five_suffice)

open Segre.Four in
example (l : Segre.Four.Label) :
    l.dims [1,4,2] = Calculator.dimensionsOf (outputPanel.labels l.vertex) :=
  l.dims_correct outputPanel

open Segre.Four in
example (m : ℕ) : (Segre.Four.Sample.sample m).Nodup ∧ (Segre.Four.Sample.sample m).length = m + 21 :=
  Segre.Four.Sample.sample_spec m

open Segre.Four in
example {H : HF} (P : Panel H) (n : ℕ) :
    Diagrams.Tests (Segre.Four.Sample.realize P (Segre.Four.Sample.labelsFor true n)) n :=
  (Segre.Four.Sample.optimal P true n).2.1

open Segre.Four in
example : Segre.Four.Label.coversIn Segre.Four.Sample.thin (.core 14) = [.core 15,.core 18] :=
  Segre.Four.Label.thin_difference.2

open Segre.Four in
example (n : ℕ) : (Segre.Four.Sample.panel .named n).length = n + 21 :=
  (Segre.Four.Sample.panel_size .named n).2

open Segre.Four in
example (u : Vec 4) : TerminalQuartic.Has (quartic.map u).out.val (fromRoots u) :=
  presented_quartic u

example {n : ℕ} {L : Segre.Blocks ℂ} (h : Segre.size L = n) :
    ∃ u : Vec n, Segre.Roots L u := Segre.roots_exist h

open Segre.Four in
example (x : Segre.RegularClasses 4) : Segre.detMap quartic (by decide) x =
    TerminalQuartic.diagram (determinant x) := detMap_quartic x

open Segre.Four in
example {A : SymSq.Projection 4 2} {x : Classes [1,4,2]} (h : SymSq.law A ∈ orbit x)
    (v : TerminalQuartic.Vertex)
    (he : ∀ s, Segre.detAt 4 (SymSq.law A) 1 s = (v.form.shear s).a) : HasDet x v :=
  from_value h v one_ne_zero (fun s ↦ (he s).trans (one_mul _).symm)

open Segre.Four in
example (A B : Gram ℂ) (s : ℂ) :
    Segre.detAt 4 (SymSq.law (pencil A B)) 1 s = (A.matrix + s • B.matrix).det := by
  rw [det_matrix,one_smul]

open Segre.Four in
example (a b s : ℤ) :
    ((linearA a).matrix + s • (linearB b).matrix).det = a + 4*s*b + 4*s^3 :=
  linear_det a b s

open Segre.Four in
example (t : Segre.Four.Parameter) : HasDet (generic t) (.regular t.val) :=
  (simple_fibre t).mpr rfl

open SymSq in
example {n q : ℕ} {A : Projection n q} {a : Classes [1,n,q]} {k : Subfield ℂ}
    (ha : SymSq.law A ∈ orbit a)
    (h : ∀ σ, Parameters.Fixes k ∅ σ → twistProjection σ A = A) :
    Descent.HasForm k a := form_of_projection ha h

open Segre.Four in
example (σ : ℂ ≃+* ℂ) (t : Segre.Four.Parameter) :
    Parameters.twistOrder σ _ (generic t) = generic (moveParameter σ t) := move_generic σ t

open SymSq in
example {n q : ℕ} {A : Projection n q} {a : Classes [1,n,q]} {k : Subfield ℂ}
    (ha : SymSq.law A ∈ orbit a) (h : DefinedKernel k A) : Descent.HasForm k a :=
  form_of_kernel ha h

open SymSq in
example {n q : ℕ} (a : Classes [1,n,q]) :
    ∃ (A : Projection n q) (j : Fin n → Fin (n+q)) (e : Vec q →ₗ[ℂ] Vec (n+q)),
      SymSq.law A ∈ orbit a ∧ Function.Injective e ∧
        ∀ i l, e (A (basis n s(i,l))) =
          (rep a).val (basisVector (j i)) (basisVector (j l)) :=
  products_from_table (a := a) (lawOrbit_refl _)

open SymSq in
example {n q : ℕ} (a : Classes [1,n,q]) (k : Subfield ℂ) :
    Descent.HasForm k a ↔ ∃ A : Projection n q, SymSq.law A ∈ orbit a ∧ DefinedKernel k A :=
  form_iff_kernel

open SymSq in
example {n q r : ℕ} {a : Classes [1,n,q]} {b : Classes [1,n,r]}
    (h : DualPair a b) (k : Subfield ℂ) : Descent.HasForm k a ↔ Descent.HasForm k b :=
  h.form_iff k

open Segre.Four in
example (k : Subfield ℂ) (v : Segre.Four.Vertex) :
    Parameters.moduliField k (diagram v) = Parameters.moduliField k (dualDiagram v) :=
  (moduli_fields v k).1.trans (moduli_fields v k).2.symm

open Segre.Four in
example (k : Subfield ℂ) (t : Segre.Four.Parameter) :
    Descent.HasForm k (generic t) ↔ t.val.getD 0 ∈ k := moving_form k t

open SymSq in
example {n : ℕ} (z : Space n) (i j : Fin n) (h : i ≠ j) :
    2 * polar n z (basis n s(i,j)) = z s(i,j) := by
  simpa [weight,h] using polar_weight z s(i,j)

open SymSq.Columns in
example {n : ℕ} {C : SymSq.Columns n} {A : SymSq.Projection n 2} {d : ℂ}
    {a : Classes [1,n,2]} (h : Writes C A d) (ha : SymSq.law A ∈ orbit a) :
    C.outputTable.Represents a := h.output_correct ha

open SymSq.Columns in
example {n : ℕ} {C : SymSq.Columns n} {A : SymSq.Projection n 2} {d : ℂ}
    (h : Writes C A d) (hs : Function.Surjective A) :
    ∃ p q, C.minor p q ≠ 0 := h.minor_exists hs

open SymSq.Columns in
example {n : ℕ} {C : SymSq.Columns n} {p q : Sym2 (Fin n)}
    (h : C.pivots = some (p,q)) : Fintype.card (Keep p q) = monomialCount n 2 - 2 :=
  keep_card (distinct (pivot_ne h))

open IntegralTable in
example (f : Fin 8 → ℤ) (v : Fin 8 → Vec 8) :
    IntegralTable.eval v (encode f) = ∑ i, (f i : ℂ) • v i := eval_encode v f

open SymSq.Columns in
example {n : ℕ} (C : SymSq.Columns n) (p q x : Sym2 (Fin n)) :
    C.eliminate p q x p = 0 ∧ C.eliminate p q x q = 0 :=
  ⟨eliminate_p _ _ _ _,eliminate_q _ _ _ _⟩

open SymSq.Columns in
example {n r : ℕ} {C : SymSq.Columns n} {A : SymSq.Projection n 2} {d : ℂ}
    {a : Classes [1,n,2]} {b : Classes [1,n,r]} (h : Writes C A d)
    (ha : SymSq.law A ∈ orbit a) (hd : SymSq.DualPair a b) :
    ∃ T, C.relationTable? = some T ∧ T.Represents b := h.relation_correct ha hd

open SymSq.Columns in
example {n : ℕ} (C : SymSq.Columns n) :
    C.relationTable?.isSome ↔ Function.Surjective C.projection := C.table_test

open Segre.Four in
example (k : Subfield ℂ) (t : Segre.Four.Parameter) :
    Descent.HasForm k (dualDiagram (.moving t)) ↔ t.val.getD 0 ∈ k :=
  dual_moving_form k t

open Segre.Four in
example (M : MatrixPair) : M.columns.projection = M.realize := M.projection

open Segre.Four in
example (x : Classes [1,4,2]) (a b : ℂ) (i j d : ℤ)
    (h : SymSq.law (linearization a b) ∈ FiniteHilbert.orbit x) (hd : (d : ℂ) ≠ 0)
    (hi : (i : ℂ) = d*a) (hj : (j : ℂ) = d*b) :
    SymSq.law (sparse i j d).realize ∈ FiniteHilbert.orbit x :=
  sparse_orbit h hd hi hj

open Segre.Four in
example (t : RationalParameter) :
    SymSq.law (movingMatrices t).realize ∈ FiniteHilbert.orbit (generic (Label.parameter t)) :=
  moving_integral t

open Segre.Four in
example : fourthZ.realize = four 0 0 := fourth_model

open Segre.Four in
example (i : Fin 12) :
    SymSq.law (regularMatrices i).realize ∈ FiniteHilbert.orbit (discrete i) :=
  regular_integral i

open Segre.Four in
example (v : Vec 3) : dropLast (putZero v) = v := drop_zero v

open Segre.Four in
example (i : Fin 8) :
    SymSq.law (ternaryZ i).realize ∈ FiniteHilbert.orbit (SingularPencil.FourVariables.old i) :=
  ternary_integral i

open Segre.Four in
example (l : Segre.Four.Label) : Function.Surjective l.matrices.columns.projection := l.onto

open Segre.Four in
example (l : Segre.Four.Label) :
    l.outputTable.Represents (diagram l.vertex) ∧ l.relationTable.Represents (dualDiagram l.vertex) :=
  ⟨l.output_correct,l.relation_correct⟩

open SymSq in
example {n q r : ℕ} {a : Classes [1,n,q]} {b : Classes [1,n,r]} (h : DualPair a b) :
    Descent.HasForm ℤ a ↔ Descent.HasForm ℤ b := h.integral_iff

open Segre.Four in
example (k : Subfield ℂ) (v : Segre.Four.Vertex) :
    Descent.HasForm k (dualDiagram v) ↔ v.scalar ∈ k := relation_form_iff k v

open Segre.Four in
example (a : Classes [1,4,2]) :
    Descent.HasForm ℤ a ↔ ∃! l : Segre.Four.Label, l.outputTable.Represents a := output_labels

open Segre.Four in
example : IsLowerSet {a : Classes [1,4,2] | Descent.HasForm ℤ a} := (output_models ℤ).2

open SymSq.Minors in
example {n q k : ℕ} (A : SymSq.Projection n q) (X Y : Fin k → Vec n) :
    minor A X Y = minor A Y X := minor_symm A X Y

open SymSq.Minors in
example {n q : ℕ} {A B : SymSq.Projection n q} (h : SymSq.TensorEquiv A B) (k : ℕ) :
    width A k = width B k := width_eq h k

open SymSq.Minors in
example {r n k q : ℕ} {J : Fin r → Fin k → Fin n} (h : Complete J)
    (A : SymSq.Projection n q) : system A k = Submodule.span ℂ (Set.range (coord A J)) :=
  h.span A

open SymSq.Minors in
example {n k : ℕ} {A : SymSq.Projection n 2} {F : Forms 2} (h : F ∈ system A k) :
    ∃ p, Chart k F p := chart h

open SymSq.Minors in
example {n k : ℕ} {A : SymSq.Projection n 2} {F : Forms 2} {t : Fin k → ℂ}
    (ht : Function.Injective t) (h : F ∈ system A k) (hz : probe t F = 0) :
    F = 0 := probe_zero ht h hz

open ColumnRank in
example {n : ℕ} {x : Fin (n+1) → ℚ} (h : x 0 ≠ 0) :
    LinearMap.ker (eliminate x) = Submodule.span ℚ {x} := ker_eliminate h

open ColumnRank in
example {n : ℕ} {xs : List (Fin n → ℤ)} {x : Fin n → ℤ} (h : x ∈ xs) :
    extend (Int.castRingHom ℂ) x ∈ space (Int.castRingHom ℂ) xs := extend_mem _ h

open ColumnRank in
example {n : ℕ} (xs : List (Fin n → ℤ)) :
    ColumnRank.count xs = Module.finrank ℂ (space (Int.castRingHom ℂ) xs) :=
  count_eq _ Int.cast_injective xs

open SymSq.Minors in
example {n r k : ℕ} {A : SymSq.Projection n 2} {J : Fin r → Fin k → Fin n}
    (h : Complete J) (hw : width A k ≠ 0) :
    ∃ p, coord A J p ≠ 0 := exists_nonzero h hw

open Segre.Four.Probe in
example : SymSq.Minors.Complete pairs ∧ SymSq.Minors.Complete triples :=
  ⟨complete_pairs,complete_triples⟩

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℤ) (i j : Fin 4) (x y : ℤ) :
    (entry A B x y i j : ℂ) = SymSq.Minors.point (x : ℂ) (y : ℂ)
      (SymSq.tensor (systemOf (Int.castRingHom ℂ) A B) (basisVector i) (basisVector j)) :=
  map_entry (Int.castRingHom ℂ) A B i j x y

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℤ) :
    SymSq.Minors.measure (cubic A B) = SymSq.Minors.width (systemOf (Int.castRingHom ℂ) A B) 3 :=
  width_three A B _ Int.cast_injective

open Segre.Four.Probe in
example {A : SymSq.Projection 4 2} {i : Fin 21} (h : SymSq.law A ∈ orbit (Segre.Four.fixed i)) :
    (SymSq.Minors.width A 2,SymSq.Minors.width A 3) = fixedRanks i := fixed_width h

open SymSq.Minors in
example (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
      ∀ x y : ℂ, (point x y).comp w.toLinearMap = point (a*x+b*y) (c*x+d*y) :=
  changed_point w

open SymSq.Minors in
example {r k : ℕ} {f : Fin r × Fin r → Fin (k+1) → ℤ} (h : ∃ p, f p ≠ 0) :
    ∃ p, select f = f p ∧ f p ≠ 0 := select_mem h

open Segre.Four.Probe in
example (v : Fin 3 → ℤ) : qrank v = qrank (ColumnRank.extend (Int.castRingHom ℂ) v) :=
  map_qrank _ Int.cast_injective v

open Segre.Four.Probe in
example (F : SymSq.Minors.Forms 2) :
    SymSq.Minors.probe two F = ![F (SymSq.Minors.point 0 1),F (SymSq.Minors.point 1 0),
      F (SymSq.Minors.point 1 1)] := probe_two F

open Segre.Four.Probe in
example (F : SymSq.Minors.Forms 2) (s c d : ℂ)
    (h : ∀ x y, F (SymSq.Minors.point x y) = s * (-2*(c*x+d*y)^3)) :
    qrank (hessian (SymSq.Minors.probe three F)) = 0 := cubic_triple h

open Segre.Four.Probe in
example (i : Fin 8) (h : i.val < 5) : topThree i ≠ 0 := three_ne i h

open Segre.Four.Probe in
example {A : SymSq.Projection 4 2} {i : Fin 8} (hi : i.val < 5)
    (ha : SymSq.law A ∈ orbit (Segre.Four.fixed (ternaryIndex i)))
    (F : SymSq.Minors.Forms 2) (hf : F ∈ SymSq.Minors.system A 3) (hn : F ≠ 0) :
    qrank (hessian (SymSq.Minors.probe three F)) = typeThree i := cubic_type hi ha hf hn

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℤ) {i : Fin 8} (hi : 6 ≤ i.val)
    (ha : SymSq.law (systemOf (Int.castRingHom ℂ) A B) ∈ orbit (Segre.Four.fixed (ternaryIndex i))) :
    quadraticRank A B = if i = 6 then 2 else 1 := quadratic_correct A B _ Int.cast_injective hi ha

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℚ) {j : Fin 9}
    (h : SymSq.law (complexify A B) ∈ orbit (Segre.Four.fixed (Segre.Four.sing j))) :
    singular A B = j := singular_correct overC overC_injective h

open Segre.Four.Probe in
example (p : Polynomial ℂ) (h : p.natDegree ≤ 4) (t : ℂ) :
    ((binomial p).shear t).a = p.eval t := binomial_eval h t

open Segre.Four.Probe in
example (M : Mat ℤ 4) : det₄ M = M.det := det₄_correct M

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℚ) (s : ℂ) :
    Segre.detAt 4 (SymSq.law (complexify A B)) 1 s = ((detInput A B).cast.shear s).a :=
  det_input_eval A B s

open Segre.Four.Probe in
example {A B : Segre.Four.Gram ℚ} {a : Classes [1,4,2]}
    (h : SymSq.law (complexify A B) ∈ orbit a) :
    (detInput A B).classify = none ↔ a ∈ SingularPencil.locus 4 := det_none h

open Segre.Four.Probe in
example (i : Fin 12) :
    regular (fixedRanks (Segre.Four.reg i)).1 (fixedRanks (Segre.Four.reg i)).2
      (determinantName (Segre.Four.kind i)) = Segre.Four.Label.core (Segre.Four.reg i) :=
  regular_table i

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℤ) :
    outputRank A B = 2 ↔ Function.Surjective (systemOf (Int.castRingHom ℂ) A B) :=
  independent _ A B Int.cast_injective

open Segre.Four.Probe in
example {A B : Segre.Four.Gram ℚ} {l : Segre.Four.Label} :
    classify A B = some l ↔ SymSq.law (complexify A B) ∈ orbit (Segre.Four.diagram l.vertex) :=
  classify_iff

open Segre.Four.Probe in
example (l : Segre.Four.Label) :
    classify (rational l.matrices).1 (rational l.matrices).2 = some l := round_trip l

open SymSq.RationalColumns in
example {n : ℕ} (M : SymSq.RationalColumns n) (d : ℕ) :
    M.denominator ∣ d ↔ ∀ p i, (M p i).den ∣ d := divides M d

open Segre.Four.Probe in
example (A B : Segre.Four.Gram ℚ) :
    (inputColumns A B).relationTable?.isSome ↔ Function.Surjective (complexify A B) :=
  input_pivots A B

open Segre.Four.Probe in
example {A B : Segre.Four.Gram ℚ} :
    (answer A B).isSome ↔ Function.Surjective (complexify A B) := answer_exists

open SymSq.Minors in
example {n q : ℕ} {A B : SymSq.Projection n q} (h : SymSq.TensorEquiv A B) (k : ℕ) :
    Matches A B k := of_tensor h k

open Segre.Four.Probe in
example (A : SymSq.Projection 4 2) :
    SymSq.Minors.system A 4 = Submodule.span ℂ {top A} := top_span A

open Segre.Four.Probe in
example {A : SymSq.Projection 4 2} (h : top A ≠ 0) :
    ∃ q : TerminalQuartic.Q, q ≠ 0 ∧ ∀ s : ℂ,
    Segre.detAt 4 (SymSq.law A) 1 s = (q.shear s).a := top_quartic h

open Segre.Four.Probe in
example {A B : SymSq.Projection 4 2} {x y : Classes [1,4,2]}
    (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (hx : x ∉ SingularPencil.locus 4) (h₄ : SymSq.Minors.Matches A B 4)
    (h₂ : SymSq.Minors.width A 2 = SymSq.Minors.width B 2)
    (h₃ : SymSq.Minors.width A 3 = SymSq.Minors.width B 3) :
    x = y := regular_unique ha hb hx h₂ h₃ h₄

open SymSq.Minors in
example {k : ℕ} {A B : SymSq.Projection 4 2} {x y : Classes [1,4,2]}
    (h : Matches A B k) (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (f : Forms 2 → ℕ) : ∃ r, Reading x k f r ∧ Reading y k f r := h.share ha hb f

open Segre.Four.Probe in
example {A B : SymSq.Projection 4 2} {x y : Classes [1,4,2]}
    (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (hx : x ∈ SingularPencil.locus 4) (hy : y ∈ SingularPencil.locus 4)
    (h₂ : SymSq.Minors.Matches A B 2) (h₃ : SymSq.Minors.Matches A B 3) :
    x = y := singular_unique ha hb hx hy h₂ h₃

open Segre.Four.Probe in
example {A B : SymSq.Projection 4 2} (ha : Function.Surjective A)
    (hb : Function.Surjective B) : SymSq.TensorEquiv A B ↔ SameData A B := tensor_iff ha hb

open Segre.Four.Probe in
example {A B C D : Segre.Four.Gram ℚ} {s t : Segre.Four.Probe.Answer}
    (hs : answer A B = some s) (ht : answer C D = some t) :
    (compareLabels s.label t.label).same ↔ SameData (complexify A B) (complexify C D) :=
  compare_matrices hs ht

open SymSq.Minors in
example {k : ℕ} {F : Forms 2} {p : Polynomial ℂ} (h : Chart k F p) :
    F = ∑ i ∈ Finset.range (k+1), p.coeff i • mon k i := h.expand

open SymSq.Minors in
example {n k : ℕ} {A : SymSq.Projection n 2}
    (h : ∀ i : Fin k, mon k i.val ∈ system A k)
    (hz : ∀ F ∈ system A k, F (point 0 1) = 0) :
    system A k = initial k k := hyperplane h hz

open SymSq.Minors in
example {n q k : ℕ} {A : SymSq.Projection n q} {z : Module.Dual ℂ (Vec q)}
    (S : Finset (Fin n)) (h : S.card < k)
    (hz : ∀ i ∉ S, ∀ j : Fin n, z (SymSq.tensor A (basisVector i) (basisVector j)) = 0)
    (F : Forms q) (hF : F ∈ system A k) : F z = 0 := zero_rows S h hz F hF

open SymSq.Minors in
example {n q : ℕ} (A : SymSq.Projection n q) :
    system A n = Submodule.span ℂ {SymSq.Minors.determinant A} := det_span A

open SymSq.Minors in
example {n q : ℕ} {A B : SymSq.Projection n q} (h : Simultaneous A B) (k : ℕ) :
    SymSq.Minors.Projective A B k := h.separate k

open SymSq.Minors in
example {n : ℕ} {A : SymSq.Projection n 2} {a : Classes [1,n,2]}
    (ha : SymSq.law A ∈ orbit a) :
    system A n ≠ ⊥ ↔ a ∉ SingularPencil.locus n := regular_system ha

open SymSq.Minors in
example {n m k : ℕ} {I : Fin k → Fin n} {J : Fin k → Fin m}
    (S : Finset (Fin n)) (T : Finset (Fin m)) (hk : S.card + T.card < k)
    (hi : Function.Injective I) (hj : Function.Injective J) :
    ∃ i, I i ∉ S ∧ J i ∉ T := outside S T hk hi hj

open SymSq.Minors in
example {n q k : ℕ} {A : SymSq.Projection n q}
    (S T : Finset (Fin n)) (hk : S.card + T.card < k)
    (hz : ∀ i ∉ S, ∀ j ∉ T, SymSq.tensor A (basisVector i) (basisVector j) = 0) :
    system A k = ⊥ := system_cover S T hk hz

open SymSq.Minors in
example {n k : ℕ} (P : LinearPencil n) (I J : Fin k → Fin n) :
    P.block I J ∈ system P.projection k := P.block_mem I J

open SymSq.Minors in
example (M : Matrix (Fin 4) (Fin 4) ℂ) (h : ∀ i, M 0 i = 0) : M.det = 0 := by
  rw [four_det]
  simp [h]

open Segre.Five.MinorExample in
example (s : Bool) : Function.Surjective (pair s) := onto s

open Segre.Five.MinorExample in
example (s : Bool) :
    SymSq.Minors.system (pair s) 3 = SymSq.Minors.initial 3 4 := lower s 3 (by decide) (by decide)

open Segre.Five.MinorExample in
example (s : Bool) :
    SymSq.Minors.system (pair s) 4 = SymSq.Minors.initial 4 4 := four s

open Segre.Five.MinorExample in
example : SymSq.Minors.system (pair false) 5 =
    Submodule.span ℂ {SymSq.Minors.mon 5 2} := left_line

open Segre.Five.MinorExample in
example (k : ℕ) : SymSq.Minors.Projective (pair false) (pair true) k := separate k

open Segre.Five.MinorExample in
example : ¬ SymSq.Minors.Simultaneous (pair false) (pair true) := incompatible

open Segre.Five.MinorExample in
example : output false ≠ output true ∧ relation false ≠ relation true := ⟨distinct,dual_distinct⟩

open Segre.Six.MinorExample in
example (s : Bool) : Function.Surjective (pair s) := onto s

open Segre.Six.MinorExample in
example (s : Bool) :
    SymSq.Minors.system (pair s) 2 = SymSq.Minors.initial 2 3 := lower s 2 (by decide) (by decide)

open Segre.Six.MinorExample in
example (s : Bool) : SymSq.Minors.system (pair s) 5 = ⊥ := upper s 5 (by decide)

open Segre.Six.MinorExample in
example : SymSq.Minors.Simultaneous (pair false) (pair true) := shared

open Segre.Six.MinorExample in
example : ¬ SymSq.TensorEquiv (pair false) (pair true) := inequivalent

open Segre.Six.MinorExample in
example : output false ≠ output true ∧ relation false ≠ relation true := ⟨distinct,dual_distinct⟩

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n : ℕ} (T : Op K n) (x : Fin n → K) :
    evaluate T (liftVec x) = x := eval_const T x

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n : ℕ} (T : Op K n) (x : Fin n → K) (j a : ℕ) :
    (Polynomial.X : K[X])^a • liftVec x - liftVec ((T^a) x) ∈ lattice T j :=
  reduces T j a x

open PencilIndex Module Polynomial in
example {n : ℕ} (T : Op ℂ n) (j : ℕ) (u : Col ℂ n) :
    u ∈ lattice T j ↔ evaluate T u ∈ LinearMap.range (T^j) := PencilIndex.mem_iff T j u

open PencilIndex Module Polynomial in
example {n : ℕ} (T : Op ℂ n) (j : ℕ) :
    finrank ℂ (Col ℂ n ⧸ lattice T j) = finrank ℂ (LinearMap.ker (T^j)) :=
  PencilIndex.dimension T j

open PencilIndex Module Polynomial in
example {n j : ℕ} {L : Submodule ℂ[X] (Col ℂ n)} (h : Cutoff L j) :
    finrank ℂ[X] L = finrank ℂ[X] (Col ℂ n) := h.rank

open PencilIndex Module Polynomial in
example {n j : ℕ} {L : Submodule ℂ[X] (Col ℂ n)} (h : Cutoff L j)
    (b : Basis (Fin n) ℂ[X] (Col ℂ n)) :
    Associated (∏ i, Submodule.smithNormalFormCoeffs b h.rank i)
      (Polynomial.X ^ finrank ℂ (Col ℂ n ⧸ L)) := h.product b

open PencilIndex Module Polynomial in
example {n k j : ℕ} (d : Fin n → ℂ[X]) (hd : ∀ i, d i ∣ Polynomial.X^j)
    (I : Fin k → Fin n) (hi : Function.Injective I) :
    (∏ i, d i) ∣ Polynomial.X^(j*(n-k)) * ∏ a, d (I a) := select_product d hd I hi

open PencilIndex Module Polynomial in
example {n k j : ℕ} {L : Submodule ℂ[X] (Col ℂ n)} (h : Cutoff L j)
    (a : PencilIndex.Alt ℂ n k) (u : Fin k → Col ℂ n) (hu : ∀ i, u i ∈ L) :
    Polynomial.X ^ finrank ℂ (Col ℂ n ⧸ L) ∣ Polynomial.X^(j*(n-k)) * a u :=
  h.weighted a u hu

open PencilIndex Module Polynomial in
example {n j : ℕ} {L : Submodule ℂ[X] (Col ℂ n)} (h : Cutoff L j) :
    ∃ u : Fin n → Col ℂ n, (∀ i, u i ∈ L) ∧
      Associated (Matrix.of u).det (Polynomial.X ^ finrank ℂ (Col ℂ n ⧸ L)) := h.attained

open PencilIndex Module Polynomial in
example {n : ℕ} (f : MultilinearMap ℂ (fun _ : Fin n ↦ ℂ) ℂ)
    (S : Set ℂ) (D : Submodule ℂ ℂ)
    (h : ∀ u : Fin n → ℂ, (∀ i, u i ∈ S) → f u ∈ D)
    (v : Fin n → ℂ) (hv : ∀ i, v i ∈ Submodule.span ℂ S) : f v ∈ D := on_span f S D h v hv

open PencilIndex Module Polynomial in
example {n j r : ℕ} {T : Op ℂ n} (h : Bound T j r)
    (v : Fin n → Col ℂ n) (hv : ∀ i, v i ∈ generators T j) :
    Polynomial.X^r ∣ PencilIndex.read v (fun i ↦ i) := by
  simpa using h.mixed (le_refl n) v (fun i ↦ i) hv

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n : ℕ} (T : Op K n) (j r : ℕ) :
    Bound T j r ↔ r ≤ finrank K (LinearMap.ker (T^j)) := bound_iff T j r

open PencilIndex Module Polynomial in
example {n : ℕ} (T : Op ℂ n) (l : Dual ℂ (Fin n → ℂ)) (v : Fin n → ℂ) :
    eval 0 (PencilIndex.extend l (relation T v)) = -l (T v) := by
  simp [eval_relation]

open PencilIndex Module Polynomial in
example {n k : ℕ} (T : Op ℂ n) (v : Fin k → Fin n → ℂ)
    (l : Fin k → Dual ℂ (Fin n → ℂ)) (z : ℂ) :
    eval z (operatorMinor T v l) =
      (Matrix.of fun i b ↦ l b (z • v i - T (v i))).det := eval_operatorMinor T v l z

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {j r : ℕ} {t : ℂ} (h : LocalBound A t j r)
    (e : ∀ k ≤ n, system B k ≤ system A k) : LocalBound B t j r := h.transfer e

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first)
    (v w : Fin k → Vec n) (t z : ℂ) :
    Polynomial.eval z (PencilIndex.operatorMinor (shift (op h) t) v (h.pairing ∘ w)) =
      minor A v w (point (t+z) (-1)) := ratio_minor h v w t z

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A : Projection n 2} (h : Regular (tensor A) first)
    (t : ℂ) (j r : ℕ) :
    LocalBound A t j r ↔ r ≤ finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) :=
  localBound_iff h t j r

open PencilIndex Module Polynomial in
example {n k : ℕ} {T : Op ℂ n} (h : k ≤ finrank ℂ (LinearMap.range T)) :
    ∃ (v : Fin k → Fin n → ℂ) (l : Fin k → Dual ℂ (Fin n → ℂ)),
      eval 0 (operatorMinor T v l) ≠ 0 := PencilIndex.nonzero h

open PencilIndex Module Polynomial in
example {n k : ℕ} {T : Op ℂ n} (h : k < finrank ℂ (LinearMap.ker T))
    (l : Fin k → Dual ℂ (Fin n → ℂ)) :
    ∃ (u : Fin n → ℂ) (a : Dual ℂ (Fin n → ℂ)), T u = 0 ∧ a u = 1 ∧ ∀ i, l i u = 0 :=
  extra_vector h l

open PencilIndex Module Polynomial in
example {n k : ℕ} {T : Op ℂ n} (h : k < finrank ℂ (LinearMap.ker T))
    (v : Fin k → Fin n → ℂ) (l : Fin k → Dual ℂ (Fin n → ℂ)) :
    ∃ (w : Fin (k+1) → Fin n → ℂ) (b : Fin (k+1) → Dual ℂ (Fin n → ℂ)),
      operatorMinor T w b = Polynomial.X * operatorMinor T v l := pad h v l

open PencilIndex Module Polynomial in
example {j r : ℕ} {T : Op ℂ 5} (h : AtOrder T j r 3) (hj : 1 ≤ j) :
    AtOrder T j r 2 := h.down (by decide) hj

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n j : ℕ} (T : Op K n) (hj : 1 ≤ j) (r : ℕ) :
    (∀ k ≤ n, n ≤ 2*k → AtOrder T j r k) ↔ r ≤ finrank K (LinearMap.ker (T^j)) :=
  upper_half T hj r

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n j : ℕ} {A : Projection n 2} (h : Regular (tensor A) first)
    (t : ℂ) (hj : 1 ≤ j) (r : ℕ) :
    UpperBound A t j r ↔ r ≤ finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) :=
  SymSq.Minors.upper_iff h t hj r

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (e : ∀ k ≤ n, n ≤ 2*k → system A k = system B k) :
    Similar (op h) (op g) := similar_of_upper h g e

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} (A : Projection n 2) (z : Dual ℂ (Vec 2)) :
    Regular (tensor A) z ↔ ∃ F ∈ system A n, F z ≠ 0 := regular_member A z

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (hg : ¬ SingularPencil.Singular B)
    (e : ∀ k ≤ n, n ≤ 2*k → system A k = system B k) :
    ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) :=
  SymSq.Minors.congruent hg e

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (hg : ¬ SingularPencil.Singular B) :
    Simultaneous A B ↔ TensorEquiv A B := SymSq.Minors.simultaneous_iff hg

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (hg : b ∉ SingularPencil.locus n) :
    a = b ↔ Simultaneous A B := SymSq.Minors.classes_iff ha hb hg

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {A B : Projection 5 2} {w : Vec 2 ≃ₗ[ℂ] Vec 2} (h : UpperMatch A B w)
    (hg : ¬ SingularPencil.Singular B) :
    (system A 2).map (change w).toLinearMap = system B 2 := h.all hg 2

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example (t : ℂ) : localSpace t 3 7 = localSpace t 0 4 := unweight t 3 7

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example (t : ℂ) : commonOrder t ⊥ = ⊤ := commonOrder_bot t

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n j : ℕ} {A : Projection n 2} (h : Regular (tensor A) first)
    (t : ℂ) (hj : 1 ≤ j) :
    (finrank ℂ (LinearMap.ker (shift (op h) t ^ j)) : ENat) = upperMinimum A t j :=
  minimum_formula h t hj

open Segre in
example (L : Segre.Blocks ℂ) (h : valid L) : (rootsOf L).card ≤ size L :=
  roots_card h

open Segre in
example {L M : Segre.Blocks ℂ} (h : valid L) (g : valid M) (hs : size L = size M)
    (he : ∀ t ∈ rootsOf L, ∀ j, 1 ≤ j → j ≤ size L →
      profile L t j = profile M t j) : L.Perm M :=
  perm_of_roots h g hs he

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {L : Segre.Blocks ℂ}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) (hl : Segre.Records (op h) L)
    (he : OrderData A B (Segre.rootsOf L)) (k : ℕ) : system A k = system B k :=
  he.systems h g hl k

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) :
    ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ t, t ∈ S ↔ SymSq.Minors.determinant A (point t (-1)) = 0 :=
  det_support h

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) :
    RootTest A B ↔ ∀ k, system A k = system B k := root_systems h g

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (h : Regular (tensor A) first) :
    a = b ↔ NumericalMatch A B := numerical_classes ha hb h

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (l : Fin k → Cov K n) :
    (operatorMinor T v l).natDegree ≤ k := operator_degree T v l

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (d : Fin k → Cov K n) (hd : DualFrame v d) :
    (operatorMinor T v d).natDegree = k := hd.degree T

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (d : Fin k → Cov K n) (hd : DualFrame v d) (l : Fin k → Cov K n)
    (hs : StableRows T v) : operatorMinor T v l =
      operatorMinor T v d * C (leadingMatrix v l).det := hs.factor hd l

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (l : Fin k → Cov K n)
    (i : Fin k) (c : Fin k → K) (hc : c i = 0) :
    operatorMinor T (pivotRows v i c) l = operatorMinor T v l := pivot_minor T i c hc v l

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (v : Fin (k+1) → Fin n → K) (d : Fin (k+1) → Cov K n) (hd : DualFrame v d)
    (i : Fin (k+1)) (c : Fin (k+1) → K) :
    DualFrame (pivotRows v i c ∘ i.succAbove) (d ∘ i.succAbove) := hd.delete i c

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin (k+1) → Fin n → K) (d : Fin (k+1) → Cov K n) (hd : DualFrame v d)
    (h : ¬ StableRows T v) : ∃ u : Fin k → Fin n → K, rowSpace T u ≤ rowSpace T v := by
  obtain ⟨u,_,_,hu,_⟩ := reduce_rows hd h
  exact ⟨u,hu⟩

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {k : ℕ} {p q : K[X]} (hp : p.natDegree ≤ k+1)
    (hq : q.natDegree ≤ k+1) (hl : q.coeff (k+1) = 1) :
    (p - p.coeff (k+1) • q).natDegree ≤ k := drop_degree hp hq hl

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (d : Fin k → Cov K n) (hd : DualFrame v d) (p : K[X]) :
    p ∈ rowSpace T v ↔ p.natDegree ≤ k ∧
      ∀ q, (∀ l, q ∣ operatorMinor T v l) → q ∣ p := row_iff hd p

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (d : Fin k → Cov K n) (hd : DualFrame v d) [IsAlgClosed K]
    (p : K[X]) : p ∈ rowSpace T v ↔ p.natDegree ≤ k ∧
      ∀ t : K, ∀ r : ℕ, (∀ l, (Polynomial.X - C t)^r ∣ operatorMinor T v l) →
        (Polynomial.X - C t)^r ∣ p := row_local hd p

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (l : Fin k → Cov K n) (i : Fin k) :
    ∃ g : (Fin n → K) →ₗ[K] K[X], ∀ x, g x = operatorMinor T (Function.update v i x) l :=
  linear_row T v l i

open PencilIndex Module Polynomial in
example {K : Type} [Field K] [Infinite K] {n : ℕ}
    (N : Fin n → Submodule K (Fin n → K)) (h : ∀ i, N i ≠ ⊤) :
    ∃ x, ∀ i, x ∉ N i := avoid N h

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [Infinite K] (D : Finset (Submodule K K[X])) :
    ∃ v : Fin k → Fin n → K, ∀ M ∈ D, (∀ l, operatorMinor T v l ∈ M) →
      ∀ (w : Fin k → Fin n → K) l, operatorMinor T w l ∈ M := row_tests T k D

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) :
    (∃ d, DualFrame v d) ↔ ∃ l, (operatorMinor T v l).coeff k ≠ 0 := frame_iff T v

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (v : Fin k → Fin n → K) (d : Fin k → Cov K n) (hd : DualFrame v d)
    {t : K} {r : ℕ} (hr : 0 < r)
    (h : ∀ l, (Polynomial.X - C t)^r ∣ operatorMinor T v l) :
    T.HasEigenvalue t ∧ r ≤ k := hd.spectrum hr h

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [Infinite K] (hk : k ≤ n) :
    ∃ v : Fin k → Fin n → K, ∃ d, DualFrame v d ∧
      ∀ t : K, ∀ r : ℕ, (∀ l, (Polynomial.X - C t)^r ∣ operatorMinor T v l) →
        ∀ (u : Fin k → Fin n → K) l, (Polynomial.X - C t)^r ∣ operatorMinor T u l :=
  joint_frame T hk

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [IsAlgClosed K] (hk : k ≤ n) :
    ∃ v : Fin k → Fin n → K, ∃ d, DualFrame v d ∧ allSpace T k = rowSpace T v :=
  one_frame T hk

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {k : ℕ} {F G : Forms 2} {p q : Polynomial ℂ}
    (hp : Chart k F p) (hq : Chart k G q) (e : restrictLine F = restrictLine G) :
    F = G := hp.eq_of_restrict hq e

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {F : Forms 2} {p : Polynomial ℂ} (e : evalLine p = restrictLine F)
    (t : ℂ) (r : ℕ) : F ∈ localSpace t 0 r ↔ (Polynomial.X - Polynomial.C t)^r ∣ p :=
  local_line e t r

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) :
    (system A k).map restrictLine = (PencilIndex.allSpace (op h) k).map evalLine :=
  ratio_image h k

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) (hk : k ≤ n)
    {F : Forms 2} {q p : Polynomial ℂ} (hq : Chart k F q) (e : evalLine p = restrictLine F) :
    F ∈ system A k ↔ p.natDegree ≤ k ∧
      ∀ t r, system A k ≤ localSpace t 0 r → F ∈ localSpace t 0 r :=
  complete_series h hk hq e

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n m k : ℕ} {A : Projection n 2} {B : Projection m 2}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) (hk : k ≤ n) (hj : k ≤ m) :
    system A k = system B k ↔ ∀ t, commonOrder t (system A k) = commonOrder t (system B k) :=
  system_eq_iff h g hk hj

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) (hk : k ≤ n) {t : ℂ}
    (ht : determinant A (point t (-1)) ≠ 0) :
    commonOrder t (system A k) = 0 := order_off h hk ht

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n m k : ℕ} {A : Projection n 2} {B : Projection m 2}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) (hk : k ≤ n) (hj : k ≤ m) :
    system A k ≤ system B k ↔ ∀ t, determinant B (point t (-1)) = 0 →
      commonOrder t (system B k) ≤ commonOrder t (system A k) :=
  inclusion_test h g hk hj

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (u : Fin (k+1) → Fin n → K)
    (l : Fin k → Cov K n) : signedMinor T u l 0 = operatorMinor T (u ∘ Fin.succ) l :=
  signed_zero T u l

open PencilIndex Module Polynomial in
example {R : Type} [CommRing R] {k : ℕ}
    (D : Matrix (Fin (k+1)) (Fin (k+1)) R) (c : Fin (k+1) → R) (i : Fin (k+1))
    (p : R) (he : ∀ b, p ∣ ∑ j, c j * D j b)
    (hm : ∀ b : Fin (k+1), p ∣ (D.submatrix i.succAbove b.succAbove).det) :
    p * p ∣ c i * D.det := replaced_row D c i p he hm

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (p : K[X])
    (h : ∀ (u : Fin (k+1) → Fin n → K) l, p ∣ operatorMinor T u l)
    (v : Fin (k+2) → Fin n → K) (l : Fin k → Cov K n) (w : Fin (k+2) → Cov K n) :
    p*p ∣ operatorMinor T (v ∘ Fin.succ ∘ Fin.succ) l * operatorMinor T v w :=
  nested_product T p h v l w

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [Infinite K] {m : ℕ} {e : Fin k → Fin m}
    (he : Function.Injective e) (l : Fin k → Cov K n) (w : Fin m → Cov K n)
    (M N : Submodule K K[X]) (h : ∃ v, operatorMinor T v l ∉ M)
    (g : ∃ v, operatorMinor T v w ∉ N) :
    ∃ v, operatorMinor T (v ∘ e) l ∉ M ∧ operatorMinor T v w ∉ N :=
  nested_choice T he l w M N h g

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {p q : K[X]} {a b r : ℕ}
    (hp : ¬ Polynomial.X^(a+1) ∣ p) (hq : ¬ Polynomial.X^(b+1) ∣ q)
    (hr : Polynomial.X^r ∣ p*q) : r ≤ a+b := product_order hp hq hr

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [Infinite K] {a b c : ℕ}
    (ha : ExactOrder T k a) (hb : ExactOrder T (k+1) b) (hc : ExactOrder T (k+2) c) :
    b+b ≤ a+c := ha.convex hb hc

open PencilIndex Module Polynomial in
example {n k : ℕ} {f : ℕ → ℕ} (h : ConvexOnRange n f) (hf : f 0 = 0) (hk : k < n) :
    f k ≤ f (k+1) := h.nondec hf hk

open PencilIndex Module Polynomial in
example {n k : ℕ} {f : ℕ → ℕ} (h : ConvexOnRange n f)
    (hb : ∀ i ≤ n, f i ≤ i) (hk : k ≤ n) :
    ∃ j ≤ n, ∀ i ≤ n, weightedValue n f j k ≤ weightedValue n f j i := h.supporting hb hk

open PencilIndex Module Polynomial in
example {n k : ℕ} {f g : ℕ → ℕ} (h : MinimumPair n f g) (hk : k ≤ n) :
    f k = (Finset.range (n+1)).sup (fun j ↦ g j - j*(n-k)) := h.inverse hk

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) (hk : k ≤ n) :
    ∃ a, ExactOrder T k a := exact_exists T hk

open PencilIndex Module Polynomial in
example {K : Type} [Field K] {n k : ℕ} (T : Op K n) [Infinite K] (hk : k ≤ n) :
    ExactOrder T k ((Finset.range (n+1)).sup
      (fun j ↦ finrank K (LinearMap.ker (T^j)) - j*(n-k))) := maximum_order T hk

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) (t : ℂ) (hk : k ≤ n) :
    PencilIndex.ExactOrder (shift (op h) t) k (orderAt A t k) := orderAt_exact h t hk

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n k : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) (t : ℂ) (hk : k ≤ n)
    {L : Segre.Blocks ℂ} (hl : Segre.Records (op h) L) :
    orderAt A t k = (Finset.range (n+1)).sup (fun j ↦ Segre.profile L t j - j*(n-k)) :=
  profile_order h hl t hk

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first) :
    (∀ k ≤ n, n ≤ 2*k → system A k ≤ system B k) ↔
      ∀ k ≤ n, system A k ≤ system B k := ordered_upper h g

open PencilIndex Module Polynomial in
example {n k : ℕ} {f g : ℕ → ℕ} (h : MinimumPair n f g) (hk : k ≤ n) (a : ℕ) :
    f k ≤ a ↔ ∀ j ≤ n, g j ≤ j*(n-k)+a := h.at_most hk a

open PencilIndex Module Polynomial in
example {n k r : ℕ} {f g p q : ℕ → ℕ} (h : MinimumPair n f g) (h' : MinimumPair n p q)
    (h0 : ∀ j, g j ≤ j*r) (h1 : q 1 = r+1) (he : ∀ j, j ≠ 1 → g j = q j)
    (hk : k ≤ n) (hr : n-k = r) : f k = 0 ∧ p k = 1 :=
  h.split_at h' h0 h1 he hk hr

open PencilIndex Segre Segre.MinorSharp in
example (r s : ℕ) : ¬ Match (left r s) (right r s) := different r s

open PencilIndex Segre Segre.MinorSharp in
example (r s j : ℕ) (hj : j ≠ 1) : profile (left r s) 0 j = profile (right r s) 0 j :=
  agree_later r s j hj

open PencilIndex Segre Segre.MinorSharp in
example {n k r s : ℕ} {f g : ℕ → ℕ} (hf : MinimumPair n f (profile (left r s) 0))
    (hg : MinimumPair n g (profile (right r s) 0)) (hk : k ≤ n) (he : n-k = r+1) :
    f k = 0 ∧ g k = 1 := split_increase hf hg hk he

open PencilIndex Segre Segre.MinorSharp in
example {n : ℕ} (hn : 2 ≤ n) : Admissible (whole n) ∧ Admissible (apart n) :=
  cyclic_admissible hn

open PencilIndex Segre Segre.MinorSharp in
example {n k : ℕ} (h : required n k) : ∃ L M, Gap n k L M := records h

open PencilIndex Segre Segre.MinorSharp in
example {n k : ℕ} (h : required n k) :
    ∃ (A B : SymSq.Projection n 2) (a b : Classes [1,n,2]), Witness k A B a b := witness h

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n q : ℕ} {A : Projection n q} (ha : Function.Surjective A) :
    system A 1 = LinearMap.range (Minors.evaluation q) := first_space ha

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {S : Set ℕ}
    (he : ∀ i ∈ S, system A i = system B i) :
    Selected A B S (LinearEquiv.refl ℂ _) := selected_refl he

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {S : Set ℕ} : Recognizes 2 S ↔ 2 ∈ S := recognizes_two

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n m : ℕ} {S : Set ℕ} (hn : 2 ≤ n) (hm : 0 < m)
    (hs : 2+m = monomialCount n 2) :
    RecognizesDual n m S ↔ ∀ k, Segre.MinorSharp.required n k → k ∈ S :=
  recognizes_dual_iff hn hm hs

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} (hn : 2 ≤ n) (D : Finset ℕ) :
    Recognizes n D ∧ D.card ≤ (if n = 2 then 1 else n/2+1) ↔ D = requiredSizes n :=
  minimum_sizes hn D

open PencilIndex Module Polynomial in
example {n : ℕ} {f g : ℕ → ℕ} (h : MinimumPair n f g) (j : ℕ) (hj : n ≤ j) :
    g j = f n := h.stop hj

open PencilIndex Module Polynomial in
example {n : ℕ} {f g : ℕ → ℕ} (h : MinimumPair n f g) {j : ℕ} (hj : f n < 2*(j+1)) :
    g (j+1) = min (f n) (g j + 1) := h.next_power hj

open PencilIndex Module Polynomial in
example {n : ℕ} {f g : ℕ → ℕ} (h : MinimumPair n f g) {i : ℕ} (hi : i < n) (hm : f n < 2*(n-i)) :
    f i = f (i+1) - 1 := h.prev_order hi hm

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) {S : Finset ℂ}
    (ht : ∀ t, determinant A (point t (-1)) = 0 → t ∈ S) :
    ∑ t ∈ S, orderAt A t n = n := order_sum h ht

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) :
    (∀ k ≤ n, system A k ≤ system B k) ↔ ShortOrders A B := short_orders_iff h g

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) :
    (∀ k ≤ n, system A k ≤ system B k) ↔ ShortPowers h g := short_powers_iff h g

open PencilIndex Module Polynomial in
example {n : ℕ} {f g p q : ℕ → ℕ} (h : MinimumPair n f g) (hp : MinimumPair n p q)
    (hm : f n = p n) : (∀ i ≤ n, f i = p i) ↔
      ∀ j, 1 ≤ j → 2*j ≤ f n → g j = q j := h.short_powers hp hm

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (mode : ℂ → Bool) :
    MixedTest h g mode ↔ RootTest A B := mixed_test_iff h g mode

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b)
    (h : Regular (tensor A) first) (mode : ℂ → Bool) :
    a = b ↔ MixedMatch h B mode := mixed_classes ha hb h mode

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A : Projection n 2} (h : Regular (tensor A) first) {S : Finset ℂ}
    (ht : ∀ t, determinant A (point t (-1)) = 0 → t ∈ S) :
    (queries A S).card ≤ n/2 := query_bound h ht

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (mode : ℂ → Bool) {S : Finset ℂ}
    (hs : ∀ t, t ∈ S ↔ determinant A (point t (-1)) = 0) :
    SameTable h g mode S ↔ MixedTest h g mode := table_mixed h g mode hs

open Module SymSq SymSq.Minors Congruence RegularPencil Operator in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first)
    (hs : ∀ t, determinant A (point t (-1)) = 0 → orderAt A t n ≤ 1) :
    system A n = system B n ↔
      ∃ f : Vec n ≃ₗ[ℂ] Vec n, ∀ x y, tensor A x y = tensor B (f x) (f y) :=
  simple_test h g hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m b : ℕ} {mode : Bool} {L M : List ℕ} (h : Contrast n m b mode L M) :
    ¬ L.Perm M := h.not_perm

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ m) :
    Contrast n m 1 false [m] [m-1,1] := first_contrast hn hm (Or.inl rfl)

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m b : ℕ} (hm : 4 ≤ m) (hd : m ≤ n) (hb : 1 ≤ b) (hs : 2*b ≤ m) :
    Contrast n m b true ([b,b] ++ LocalTest.part (m-2*b)) ([b+1] ++ LocalTest.part (b-1) ++ LocalTest.part (m-2*b)) :=
  single_power hm hd hb hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m b : ℕ} (hd : m ≤ n) (hb : 2 ≤ b) (hs : 2*b ≤ m) :
    Contrast n m b false ((m-2*b+2)::2::repeated (b-2)) ((m-2*b+2)::1::1::repeated (b-2)) :=
  single_order hd hb hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m b : ℕ} (hn : 3 ≤ n) (hd : m ≤ n) (hb : 1 ≤ b) (hs : 2*b ≤ m) (mode : Bool) :
    ∃ L M, Contrast n m b mode L M := contrast hn hd hb hs mode

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example (P : Segre.Blocks ℂ) (t : ℂ) : total P t + size (rest P t) = size P := rest_size P t

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {P : Segre.Blocks ℂ} {t : ℂ} {L : List ℕ}
    (h : LocalTest.Shape (size P) (total P t) L) (z : ℂ) :
    total (LocalTest.replace P t L) z = total P z := h.total_eq z

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n m b : ℕ} {mode : Bool} {L M : List ℕ} (h : Contrast n m b mode L M)
    (P : Segre.Blocks ℂ) (t : ℂ) :
    ¬ Match (LocalTest.replace P t L) (LocalTest.replace P t M) := h.separates P t

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {P : Segre.Blocks ℂ} {t : ℂ} {L : List ℕ}
    (h : Regular (tensor A) first) (hl : Records (op h) (LocalTest.replace P t L)) :
    PencilIndex.MinimumPair n (orderAt A t) (steps L) := local_pair h hl

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n : ℕ} {D : Projection n 2} (U : LocalTest.Fiber D) (t : ℂ) :
    orderAt U.pencil t n = orderAt D t n := U.orders t

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n : ℕ} {D : Projection n 2} {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}
    (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hx : X ∈ queries D S) :
    ∃ U V : LocalTest.Fiber D, U.algebraClass ≠ V.algebraClass ∧
      ∀ Y ∈ queries D S, Y ≠ X → value U mode Y = value V mode Y :=
  omit_query hn g hd mode hx

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n : ℕ} {D : Projection n 2} (U : LocalTest.Fiber D) (S : Finset ℂ) :
    queries U.pencil S = queries D S := U.queries_eq S

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {n : ℕ} {D : Projection n 2} {S : Finset ℂ}
    (hn : 3 ≤ n) (g : Regular (tensor D) first) (hd : Function.Surjective D)
    (mode : ℂ → Bool) (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    {C : Finset (Σ _ : ℂ, ℕ)} (hc : C ⊆ queries D S) :
    LocalTest.Separates D mode C ↔ C = queries D S := essential hn g hd mode hs hc

open Module SymSq SymSq.Minors Segre Segre.LocalTest RegularPencil Congruence in
example {D : Projection 2 2} (mode : ℂ → Bool) : LocalTest.Separates D mode ∅ := size_two mode

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {A : ℂ → Projection 4 2} (h : Arc A) (hr : Regular (tensor (A 0)) first) :
    ∀ᶠ t in Filter.cofinite, Regular (tensor (A t)) first := regular_often h hr

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Blocks ℂ} {x : Classes [1,n,2]} {A : Projection n 2}
    (h : Regular (tensor A) first) (hl : Records (op h) L) (hx : Represents L x) :
    law A ∈ orbit x := Deformation.in_orbit h hl hx

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {A : Projection 3 2} (h : Regular (tensor A) first) (T : End ℂ (Vec 3))
    (hp : Presents T (member (tensor A) first) (member (tensor A) second)) :
    Operator.Similar T (op h) := ratio_similar h hp (by simp [Vec])

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (P : Deformation.Pair (Vec 3)) (hi : Function.Injective P.base) :
    Regular (tensor (P.projection (LinearEquiv.refl ℂ _))) first := P.regular _ hi

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (P : ℂ → Deformation.Pair (Vec 3)) (h : PolynomialPair P) :
    Arc (fun t ↦ (P t).projection (LinearEquiv.refl ℂ _)) := h.arc _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (p q : ℕ) : Function.Injective (sumForm (anti ℂ p) (anti ℂ q)) :=
  sum_injective (anti_injective _ _) (anti_injective _ _)

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {S T : End ℂ (Vec 4)} (h : Deforms S T) (a : ℂ) :
    Deforms (S.prodMap (jordan a 3)) (T.prodMap (jordan a 3)) :=
  h.sum (admits_block _ _)

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {S T : End ℂ (Vec 4)} (h : Deforms S T) (a : ℂ) :
    Deforms (S+a • 1) (T+a • 1) := h.translate a

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (d : ℕ) : (step ℂ 5 ^ d) (atom 5 2) = atom 5 (2+d) := power_atom _ _ _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (m i j : ℕ) : anti ℂ m (atom m i) (atom m j) = delta m (i+j) :=
  anti_atoms m i j

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (z : ℕ → ℂ) : conv 5 z (delta 4) 1 = z 2 := by
  rw [conv_delta (by decide : 4 ≤ 5)]
  rfl

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {t : ℂ} (ht : t ≠ 0) (s : ℕ) :
    conv 5 (shear 3 t) (longMoment 5 t) s = crossMoment 5 2 t s := conv_long 5 2 ht s

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {t : ℂ} (ht : t ≠ 0) :
    conv 5 (shear 3 t) (crossMoment 5 2 t) 2 + correction 5 2 t 2 = -1 := by
  rw [conv_cross (by decide : 2 ≤ 5) ht]
  norm_num [shortMoment]

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {t : ℂ} (ht : t ≠ 0) (i j : ℕ) :
    original 4 0 t (shifted 4 (shear 4 t) i,atom 0 i)
      (shifted 4 (shear 4 t) j,atom 0 j) = shortMoment 4 0 t (i+j) :=
  short_entry (by decide : 0 ≤ 4) ht i j

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (t : ℂ) (i j : Slots 5 1) : entry 5 1 t 1 i j = entry 5 1 t 1 j i :=
  entry_symm _ _ _ _ _ _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (M : Fin 4 → Fin 4 → ℂ) (i j : Fin 4) :
    gram (chainBasis 4) M (chainBasis 4 i) (chainBasis 4 j) = M i j :=
  gram_eval _ _ _ _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example : PolynomialPair (family 6 0) := family_curve 6 0

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (s : ℕ) : shortMoment 6 2 0 s = -delta 3 s := short_zero (by decide) s

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (a : ℂ) : Deforms ((jordan a 4).prodMap (jordan a 0))
    ((jordan a 3).prodMap (jordan a 1)) := jordan_deforms (by decide : 0 < 4) a

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (a : ℚ) : Records (jordan a 0) [] := single_record a 0

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (a : ℂ) {x y : Classes [1,6,2]}
    (hx : Represents (withPair a 5 1 []) x) (hy : Represents (withPair a 4 2 []) y) :
    y ≤ x := transfer_le (by decide : 1 < 5) hx hy

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {K : Type} {L M : Blocks K} (h : Dominates L M) (hl : valid L)
    (hs : size L = size M) (a : K) : total L a = total M a := h.totals hl hs a

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℚ} (h : Dominates L M) (hl : valid L) (hm : valid M)
    (hs : size L = size M) (hne : ¬L.Perm M) :
    ∃ a q p, StrictInterval L M a q p := h.interval hl hm hs hne

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℚ} (h : Dominates L M) (s : StrictInterval L M 0 1 4) :
    (0,1) ∈ L := (s.blocks h).2 (by decide)

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (a : ℚ) (R : Blocks ℚ) : size (withPair a 4 2 R) = size (withPair a 5 1 R) :=
  pair_fixed_size (by decide : 1 < 5) _ _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (R : Blocks ℚ) : profile (withPair 0 4 2 R) 0 3 =
    profile (withPair 0 5 1 R) 0 3 + 1 := by
  simpa using profile_transfer (by decide : 1 < 5) (0 : ℚ) 0 R 3

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example (R : Blocks ℚ) : blockSquare (withPair 0 4 2 R) + 6 = blockSquare (withPair 0 5 1 R) :=
  transfer_drop (by decide : 1 < 5) _ _

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℂ} {k : ℕ} (h : Deformation.Path L M k) :
    blockSquare M + 2*k ≤ blockSquare L := h.bound

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℚ} (hl : valid L) (hm : valid M) :
    (∃ k, Deformation.Path L M k) ↔ size L = size M ∧ Dominates L M :=
  Deformation.path_iff hl hm

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L M : Blocks ℂ} {x y : Classes [1,n,2]}
    (hx : Represents L x) (hy : Represents M y) (h : Dominates L M) : y ≤ x :=
  dominance_le hx hy h

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L M : Blocks ℂ} {x y : Classes [1,n,2]}
    (hx : Represents L x) (hy : Represents M y) (h : Dominates L M)
    (hne : ¬L.Perm M) : y < x := dominance_lt hx hy h hne

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n q : ℕ} {A B C : Projection n q} (h : Fixed.Limit A B) (g : Fixed.Limit B C) :
    Fixed.Limit A C := h.trans g

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {d : ℕ} {F : Law d → (ℂ → ℂ)} (h : PolyValue F)
    {S : Set (Law d)} {b : Law d} (hb : b ∈ lawClosure S)
    {U : Submodule ℂ (ℂ → ℂ)} (hs : ∀ a ∈ S, F a ∈ U) : F b ∈ U :=
  h.closure hb hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {d : ℕ} {M : Law d → Matrix (Fin 3) (Fin 3) (Forms 2)}
    (h : ∀ i j, PolyValue (fun b ↦ M b i j)) :
    PolyValue (fun b ↦ (M b).det) := PolyValue.det h

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example (A : Projection 4 3) (X Y : Fin 2 → Vec 4) :
    readMinor 3 X Y (law A) = minor A X Y := read_minor _ _ _

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 6 3} (h : Fixed.Limit A B) : system B 4 ≤ system A 4 :=
  h.inclusion 4

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L : Segre.Blocks ℂ}
    (h : Fixed.Has A L) (g : Fixed.Has B L) : law B ∈ inputOrbit A := h.orbit g

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 4 2} {S T : End ℂ (Vec 4)} {L M : Segre.Blocks ℂ}
    (h : Deformation.Deforms S T) (hl : Records S L) (hm : Records T M)
    (ha : Fixed.Has A L) (hb : Fixed.Has B M) : Fixed.Limit A B :=
  Fixed.of_deforms h hl hm ha hb

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 5 2} (a : ℂ)
    (ha : Fixed.Has A (Deformation.withPair a 4 1 []))
    (hb : Fixed.Has B (Deformation.withPair a 3 2 [])) : Fixed.Limit A B :=
  Fixed.transfer (by decide : 1 < 4) ha hb

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) :
    Fixed.Limit A B ↔ ∀ k ≤ n, n ≤ 2*k → system B k ≤ system A k :=
  Fixed.upper_iff h g

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 3} (w : Vec 3 →ₗ[ℂ] Vec 2) (h : Fixed.Limit A B) :
    Fixed.Limit (pull A LinearMap.id w) (pull B LinearMap.id w) := h.post w

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 7 2} (hg : ¬ SingularPencil.Singular B) :
    Fixed.Limit A B ↔ ∀ k ≤ 7, 7 ≤ 2*k → system B k ≤ system A k :=
  regular_target hg

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} (h : Regular (tensor A) first)
    (g : Regular (tensor B) first) (mode : ℂ → Bool) :
    Fixed.Limit A B ↔ MixedLE h g mode := Fixed.mixed_iff h g mode

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n q r : ℕ} {a b : Classes [1,n,q]} {x y : Classes [1,n,r]}
    (hx : DualPair a x) (hy : DualPair b y) : y ≤ x ↔ b ≤ a := polar_le_iff hx hy

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {a b : Classes [1,n,2]}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (ha : law A ∈ orbit a) (hb : law B ∈ orbit b) (e : Fixed.Limit A B) :
    b < a ↔ ∃ k ≤ n, n ≤ 2*k ∧ system B k < system A k := e.strict_iff h g ha hb

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example (S : Set ℕ) : Fixed.Decides 5 S ↔ Recognizes 5 S := decides_recognizes (by decide)

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {D : Projection n 2} (U V : LocalTest.Fiber D) (mode : ℂ → Bool)
    {S : Finset ℂ} (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0) :
    Fixed.Limit U.pencil V.pencil ↔
      ∀ X ∈ queries D S, LocalTest.value U mode X ≤ LocalTest.value V mode X :=
  fiber_iff U V mode hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 4 3} (h : Fixed.Limit A B) (hb : Function.Surjective B) :
    Function.Surjective A := h.surjective hb

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {D A : Projection 5 2} {U V : LocalTest.Fiber D}
    (h : Fixed.Limit U.pencil A) (g : Fixed.Limit A V.pencil) :
    ∃ W : LocalTest.Fiber D, W.pencil = A := Fixed.between h g

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {D : Projection 5 2} {U V : LocalTest.Fiber D} {mode : ℂ → Bool}
    {S : Finset ℂ} {X : Σ _ : ℂ, ℕ} (h : Fixed.Jump U V mode S X) :
    ∃ W : LocalTest.Fiber D, Fixed.Jump U W mode S X ∧ ∀ Z : LocalTest.Fiber D,
      Fixed.Jump U Z mode S X → LocalTest.value W mode X ≤ LocalTest.value Z mode X :=
  h.minimal

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {D : Projection 5 2} (g : Regular (tensor D) first)
    (hd : Function.Surjective D) (mode : ℂ → Bool) {S : Finset ℂ}
    (hs : ∀ t, t ∈ S ↔ determinant D (point t (-1)) = 0)
    {X : Σ _ : ℂ, ℕ} (hx : X ∈ queries D S) :
    ∃ U V : LocalTest.Fiber D, Fixed.Jump U V mode S X ∧ Fixed.Covers U.pencil V.pencil ∧
      V.algebraClass < U.algebraClass := query_cover (by decide) g hd mode hs hx

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℚ} (h : Deformation.Move L M 0 0 4) :
    ¬ Dominates M L := h.strict

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M N : Segre.Blocks ℚ} {b : ℚ} {u v : ℕ}
    (h : Deformation.Move L M 0 1 5) (g : Dominates N M)
    (s : StrictInterval L N b u v) : 0 = b ∧ 1 ≤ u ∧ v ≤ 5 := h.nested g s

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M N : Segre.Blocks ℂ} (h : Deformation.Move L M 0 2 4)
    (hl : valid L) (hn : valid N) (hs : Segre.size L = Segre.size N)
    (u : Dominates L N) (v : Dominates N M) : Dominates N L ∨ Dominates M N :=
  h.no_middle (.inl rfl) hl hn hs u v

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℚ} (hp : (0,4) ∈ L) :
    ∃ R, L.Perm (withPair 0 4 0 R) := pair_of_blocks (by decide) hp (by omega)

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M N : Segre.Blocks ℚ} (h : Deformation.Move L M 0 1 5)
    (g : Deformation.Move L N 0 1 3) : ¬ Dominates M N := h.proper g (.inr (by decide))

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℚ} (h : Deformation.Move L M 0 1 5)
    (hr : (0,3) ∈ L) (hl : valid L) :
    ∃ N : Segre.Blocks ℚ, valid N ∧ Segre.size N = Segre.size L ∧ Dominates L N ∧
      ¬ Dominates N L ∧ Dominates N M ∧ ¬ Dominates M N :=
  h.middle (by rintro (e|e); · omega
               exact e 3 (by decide) (by decide) hr) hl

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℚ} (hl : valid L) (hm : valid M)
    (hs : Segre.size L = Segre.size M) : ProfileCover L M ↔
      ∃ a q p, Deformation.Move L M a q p ∧ Deformation.Adjacent L a q p :=
  profile_cover_iff hl hm hs

open Module SymSq SymSq.Minors Segre Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℚ} (hl : valid L) (hm : valid M)
    (hs : Segre.size L = Segre.size M) : ProfileCover L M ↔ BlockCover L M :=
  block_cover_iff hl hm hs

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}
    (ha : Fixed.Has A L) (hb : Fixed.Has B M) :
    Fixed.Covers A B ↔ Deformation.BlockCover L M := Fixed.covers_iff ha hb

open Module SymSq SymSq.Minors Segre Segre.LocalTest SymSq.Fixed RegularPencil Congruence in
example {A B : Projection 6 2} {a : ℂ}
    (ha : Fixed.Has A [(a,4),(a,2)]) (hb : Fixed.Has B [(a,3),(a,3)]) :
    Fixed.Covers A B := six_balance ha hb

open BinaryForms BinaryForms.Relative MvPolynomial in
example {p : MvPolynomial (Fin 3) ℤ} (hp : p.IsSymmetric) :
    ∃ q : MvPolynomial (Fin 3) ℤ, ∀ (f : ℤ →+* ℂ) (u : Fin 3 → ℂ),
      eval₂Hom f u p = eval₂Hom f (elementary u) q := Relative.factor hp

open BinaryForms BinaryForms.Relative MvPolynomial in
example {S : Set (Unit × (Fin 2 → ℂ))} {x : Fin 2 → ℂ}
    (h : ∀ σ : Equiv.Perm (Fin 2), ¬ Joint (fun _ ↦ RingHom.id ℂ) S () (x ∘ σ)) :
    ∃ p : MvPolynomial (Fin 2) ℂ, (∀ a y, (a,y) ∈ S → eval₂Hom (RingHom.id ℂ) y p = 0) ∧
      ∀ σ : Equiv.Perm (Fin 2), eval₂Hom (RingHom.id ℂ) (x ∘ σ) p = 1 :=
  Relative.separate Function.surjective_id h

open BinaryForms BinaryForms.Relative MvPolynomial in
example {S : Set (ℂ × (Fin 3 → ℂ))} {x : Fin 3 → ℂ}
    (h : Joint (fun _ ↦ RingHom.id ℂ) (down S) 0 (elementary x)) :
    ∃ σ : Equiv.Perm (Fin 3), Joint (fun _ ↦ RingHom.id ℂ) S 0 (x ∘ σ) :=
  Relative.lift Function.surjective_id h

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {S : Set (Law 5 × Vec 3)} {b : Law 5} {u : Vec 3}
    (h : JointLimit (BinaryForms.Relative.down S) b (BinaryForms.elementary u)) :
    ∃ σ : Equiv.Perm (Fin 3), JointLimit S b (u ∘ σ) := joint_lift h

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {F : Law 6 → Vec 4} {D : Law 6 → ℂ}
    (hf : ∀ i, PolyOn lawCoordinates (fun b ↦ F b i))
    (hd : PolyOn lawCoordinates D) (p : Coeffs 6 4) :
    ∃ k : ℕ, PolyOn lawCoordinates
      (fun b ↦ atPoint b (fun i ↦ F b i / D b) p * D b ^ k) := clear_joint hf hd p

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n q m : ℕ} {x y : Classes [1,n,q]} {B : Projection n q} {S : Set (Law (n+q) × Vec m)}
    {F : Law (n+q) → Vec m} {D : Law (n+q) → ℂ} (h : y ≤ x) (hb : SymSq.law B ∈ orbit y)
    (hf : ∀ i, PolyOn lawCoordinates (fun b ↦ F b i)) (hd : PolyOn lawCoordinates D)
    (hn : D (SymSq.law B) ≠ 0) (hs : ∀ C : Projection n q, SymSq.law C ∈ orbit x → D (SymSq.law C) ≠ 0 →
      (SymSq.law C,(show Vec m from fun i : Fin m ↦ F (SymSq.law C) i / D (SymSq.law C))) ∈ S) :
    JointLimit S (SymSq.law B) (fun i ↦ F (SymSq.law B) i / D (SymSq.law B)) := graph_limit (n := n) (q := q) (m := m) h hb hf hd hn hs

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {L : Segre.Blocks ℂ} {u : Vec 5} (hl : Segre.valid L) (hu : Roots L u) :
    ∃ ι, Positions L u ι := positions (by decide) hl hu

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {L M : Segre.Blocks ℂ} {u : Vec 5} {ι : ℂ → Fin 5}
    (hu : Roots L u) (hi : Positions L u ι) (h : Match L M) :
    ∃ v ∈ BinaryForms.images u, Roots M v ∧ (relabel L (v ∘ ι)).Perm M := track hu hi h

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {L : Segre.Blocks ℂ} {u w : Vec 5} {ι κ : ℂ → Fin 5}
    (h : BinaryForms.Limit (BinaryForms.images u) w) (hi : Positions L u ι) (hk : Positions L u κ) :
    relabel L (w ∘ ι) = relabel L (w ∘ κ) := positions_independent h hi hk

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {S : Set (Law 5 × Vec 3)} {b : Law 5} {u : Vec 3}
    (h : JointLimit S b u) {D : Polynomial (Coeffs 5 3)} (hd : D.Monic)
    (P : Polynomial (Coeffs 5 3)) (hz : ∀ a v, (a,v) ∈ S →
      D.map (atPoint a v) ∣ P.map (atPoint a v)) :
    D.map (atPoint b u) ∣ P.map (atPoint b u) := joint_dvd h hd P hz

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {S : Set (Law 5 × Vec 3)} {b : Law 5} {u : Vec 3} {t : ℂ}
    (h : JointLimit S b u) (P : Polynomial (Coeffs 5 3)) (hu : ∀ i, u i = t)
    (hi : ∀ a v, (a,v) ∈ S → Function.Injective v)
    (hp : ∀ a v, (a,v) ∈ S → ∀ i, Polynomial.X - Polynomial.C (v i) ∣ P.map (atPoint a v)) :
    (Polynomial.X - Polynomial.C t)^3 ∣ P.map (atPoint b u) := by
  simpa using Collision.order_sum (ι := id) (T := Finset.univ) (t := t)
    h (fun _ ↦ 1) P (fun i _ ↦ hu i)
    (fun a v hv ↦ (hi a v hv).injOn)
    (fun a v hv i _ ↦ by simpa using hp a v hv i)

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} (A : Projection n 2) (u : Vec n) (I J : Fin 2 → Vec n) :
    evalLine ((variableMinor I J).map (atPoint (SymSq.law A) u)) =
      restrictLine (Minors.minor A I J) := variable_eval A u I J

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} (g : Regular (tensor B) first)
    (hk : k ≤ n) {t : ℂ} {j : ℕ} :
    j ≤ orderAt B t k ↔ ∀ I J : Fin k → Vec n,
      (Polynomial.X - Polynomial.C t)^j ∣
        (variableMinor I J).map (atPoint (SymSq.law B) 0) := by
  exact Collision.order_iff g hk 0 t j

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L : Segre.Blocks ℂ} {f : ℂ → ℂ}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hf : Set.InjOn f (rootsOf L)) (hl : Records (op h) L)
    (hm : Records (op g) (relabel L f)) {t : ℂ} (ht : t ∈ rootsOf L) :
    orderAt B (f t) n = orderAt A t n := relabel_order h g hf hl hm ht le_rfl

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {A B : Projection n 2}
    {L M : Segre.Blocks ℂ} {u v : Vec n} {ι : ℂ → Fin n}
    (hn : 2 ≤ n) (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hu : Roots L u) (hi : Positions L u ι) (hv : Roots M v) (hle : y ≤ x) :
    ∃ σ : Equiv.Perm (Fin n), Bounds A B L ((v ∘ σ) ∘ ι) := by
  obtain ⟨σ,_,hb'⟩ := Collision.necessary hn ha hb h g hl hm hu hi hv hle
  exact ⟨σ,hb'⟩

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example (a b : ℂ) : total (pack [(a,2),(a,3)]) b = if a = b then 5 else 0 := by
  rw [pack_total]
  by_cases h : a = b <;> simp [h]

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example (a : ℂ) : maxAt [(a,3),(a,5),(a,1)] a = 5 := by
  apply le_antisymm
  · refine maxAt_le ?_
    simp
  · exact le_maxAt (z := (a,5)) (by simp)

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example (a b : ℂ) : ∃ rows, Ranked rows ∧ [(a,1),(b,4),(a,3)].Perm rows.flatten :=
  ranked_exists (by simp)

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) (a : ℂ) :
    Segre.profile rows.flatten a 2 ≤ 2 + total (rows.drop 1).flatten a := by
  simpa using hr.cut_le 1 a 2

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    (h : Regular (tensor A) first) (hl : Records (op h) L) (hr : Ranked rows)
    (he : L.Perm rows.flatten) (t : ℂ) :
    orderAt A t n = total rows.flatten t := by
  simpa using hr.order he h hl t le_rfl

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) :
    (joined rows id).Perm rows.flatten := by
  simpa [relabel] using hr.joined_perm (f := id) Function.injective_id.injOn

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example (a b : ℂ) : total (joined [[(a,2),(b,3)]] (fun _ ↦ a)) a = 5 := by
  rw [joined_total]
  simp [relabel]

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) (a : ℂ) :
    Ranked (mergeRows rows (fun _ ↦ a)) := hr.merge _

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    (h : Regular (tensor A) first) (hl : Records (op h) L) (hr : Ranked rows)
    (he : L.Perm rows.flatten) (t : ℂ) :
    ∑ a ∈ rootsOf L, orderAt A a n = total (joined rows (fun _ ↦ t)) t := by
  simpa [cluster,joined] using hr.sum_orders he h hl (fun _ ↦ t) t le_rfl

open Module SymSq SymSq.Minors Segre Segre.Collision RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ}
    {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) (he : L.Perm rows.flatten)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) (t : ℂ) :
    Bounds A B L (fun _ ↦ t) ↔ Segre.Deformation.Dominates (joined rows (fun _ ↦ t)) M :=
  hr.bounds_iff he h g hl hm _

open Module Polynomial Segre Segre.Collision in
example {p d : ℚ[X]} (h : d ∣ p) :
    Function.Surjective (Collision.reduce h) := reduce_onto h

open Module Polynomial Segre Segre.Collision in
example {p : ℚ[X]} (hp : p.Monic) :
    finrank ℚ (LinearMap.ker (times p p)) = p.natDegree :=
  times_nullity hp hp dvd_rfl dvd_rfl ⟨1,0,by simp⟩

open Module Polynomial Segre Segre.Collision in
example {b : ℚ[X]} (hb : b.Monic) :
    finrank ℚ (LinearMap.ker (times (b^4) (b^6))) = b.natDegree * 4 :=
  factor_nullity (m := 4) (hb.pow 4) hb (q := 1) (mul_one _).symm isCoprime_one_left 6

open Module Polynomial Segre Segre.Collision in
example {p : ℚ[X]} (a : ℚ) (he : p = (Polynomial.X-Polynomial.C a)^5) :
    finrank ℚ (LinearMap.ker (Operator.shift (companionOp p) a ^ 3)) = 3 := by
  subst p
  exact companion_nullity (m := 5) ((monic_X_sub_C a).pow 5) 1 (mul_one _).symm isCoprime_one_left 3

open Module Polynomial Segre Segre.Collision in
example (a b : ℤ) : (rowPoly [(a,2),(b,3)] id).natDegree = 5 := by
  rw [row_degree]; rfl

open Module Polynomial Segre Segre.Collision in
example (a : ℚ) : Records (companionOp (rowPoly [(a,2),(a,3)] id))
    (pack [(a,2),(a,3)]) := cyclic_record (by simp)

open Module Polynomial Segre Segre.Collision in
example {p : ℚ[X]} (hp : p.Monic) {x : AdjoinRoot p} (hx : x ≠ 0) :
    ∃ k, Collision.residue hp (x * AdjoinRoot.mk p (Polynomial.X^k)) ≠ 0 :=
  residue_detects hp hx

open Module Polynomial Segre Segre.Collision in
example (a : ℚ) : Function.Injective (productForm ((monic_X_sub_C a).pow 4)) :=
  product_injective _

open Module Polynomial Segre Segre.Collision in
example {p : ℚ[X]} (hp : p.Monic) (hd : p.natDegree = 4) (i : Fin 4) :
    powerMap hp hd (Pi.basisFun ℚ (Fin 4) i) = AdjoinRoot.mk p (Polynomial.X^i.val) :=
  powerMap_apply hp hd i

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p : Polynomial ℂ} (hp : p.Monic) (hd : p.natDegree = 5) :
    Function.Injective (hankelPair p 5).base := hankel_injective hp hd

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (a : ℂ) (ι : ℂ → Fin 5) (x y : Vec 5) :
    PolyOn id (fun v : Vec 5 ↦ hankel (rowPoly [(a,5)] (v ∘ ι)) 5 1 x y) :=
  hankel_poly _ ι _ _ x y

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Segre.Blocks ℂ} {P : Segre.Deformation.Pair (Vec n)}
    (h : Carries P L) (e : Vec n ≃ₗ[ℂ] Vec n) :
    ∃ g : Regular (tensor (P.projection e)) first, Records (op g) L := h.standard e

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (a b t : ℂ) :
    Carries (hankelPair (rowPoly [(a,2),(b,3)] (fun _ ↦ t)) 5)
      (pack [(t,2),(t,3)]) :=
  row_carries (L := [(a,2),(b,3)]) (by simp) (fun _ ↦ t)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (L : Segre.Blocks ℂ) (ι : ℂ → Fin 4) :
    Varies (fun v : Vec 4 ↦ hankelPair (rowPoly L (v ∘ ι)) (Segre.size L)) :=
  varies_row L ι

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) (ι : ℂ → Fin 4) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (F : Vec 4 → Segre.Deformation.Pair V),
      Varies F ∧ Carries (F 0) (joined rows ((0 : Vec 4) ∘ ι)) := by
  obtain ⟨V,hv,hm,hd,F,hf,hc⟩ := hr.family ι
  exact ⟨V,hv,hm,hd,F,hf,hc 0⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows)
    (hd : Segre.size rows.flatten = n) (ι : ℂ → Fin n) :
    ∃ A : Vec n → Projection n 2, ∀ v,
      ∃ h : Regular (tensor (A v)) first, Records (op h) (joined rows (v ∘ ι)) := by
  obtain ⟨A,_,hc⟩ := hr.projections hd ι
  exact ⟨A,hc⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Vec n → Projection n 2} {S : Set (Vec n)} {x : Classes [1,n,2]}
    {w : Vec n} (hp : ∀ x y i, PolyOn id (fun v ↦ tensor (A v) x y i))
    (hw : BinaryForms.Limit S w) (hs : ∀ v ∈ S, SymSq.law (A v) ∈ orbit x) :
    SymSq.law (A w) ∈ lawClosure (orbit x) := family_limit hp hw hs

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Segre.Blocks ℂ} {u v : Vec n} {ι : ℂ → Fin n}
    (hi : Positions L u ι) (hv : v ∈ BinaryForms.images u) :
    Match L (relabel L (v ∘ ι)) := hi.match_image hv

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    {x : Classes [1,n,2]} {u : Vec n} {ι : ℂ → Fin n}
    (hr : Ranked rows) (he : L.Perm rows.flatten) (hx : Represents L x) (hi : Positions L u ι) :
    Represents (joined rows (u ∘ ι)) x := hr.rep_image he hx hi (BinaryForms.images.refl _)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    {x y : Classes [1,n,2]} {u w : Vec n} {ι : ℂ → Fin n}
    (hr : Ranked rows) (he : L.Perm rows.flatten) (hx : Represents L x)
    (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hy : Represents (joined rows (w ∘ ι)) y) :
    y ≤ x := hr.merged_le he hx hi hw hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L M : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    {x y : Classes [1,n,2]} {u w : Vec n} {ι : ℂ → Fin n}
    (hr : Ranked rows) (he : L.Perm rows.flatten) (hx : Represents L x)
    (hy : Represents M y) (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hd : Dominates (joined rows (w ∘ ι)) M) :
    ∃ z, Represents (joined rows (w ∘ ι)) z ∧ y ≤ z ∧ z ≤ x :=
  hr.factor he hx hy hi hw hd

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {A B : Projection n 2}
    {L M : Segre.Blocks ℂ} {u w : Vec n} {ι : ℂ → Fin n}
    (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M)
    (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w)
    (hd : Bounds A B L (w ∘ ι)) : y ≤ x := Collision.sufficient ha hb h g hl hm hi hw hd

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L M : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    {x y : Classes [1,n,2]} {u : Vec n} {ι : ℂ → Fin n}
    (hr : Ranked rows) (he : L.Perm rows.flatten) (hx : Represents L x)
    (hn : 2 ≤ n) (hy : Represents M y) (hu : Roots L u) (hi : Positions L u ι)
    (hle : y ≤ x) : ∃ w, Dominates (joined rows (w ∘ ι)) M := by
  obtain ⟨w,_,hd⟩ := (hr.limit_iff he hn hx hy hu hi).mp hle
  exact ⟨w,hd⟩

open BinaryForms in
example (u : Vec 5) : BinaryForms.Limit (BinaryForms.images u) (fun _ ↦ 0) :=
  constant_limit u 0

open BinaryForms in
example (u : Vec 5) (a b c : ℂ) :
    ContinuousAt (BinaryForms.collapse u a b c) 0 := collapse_continuous u a b c

open BinaryForms in
example (u : Vec 5) (a : ℂ) :
    BinaryForms.Limit (BinaryForms.images u) (BinaryForms.exception a 1 0 ∘ u) :=
  exception_limit u a 1 0

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} {u : Vec 5} {f : ℂ → ℂ} (ha : Allowed L f)
    (hu : Roots L u) : BinaryForms.Limit (BinaryForms.images u) (f ∘ u) :=
  ha.limit hu

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} {u w : Vec 5} {ι : ℂ → Fin 5}
    (hi : Positions L u ι) (hw : BinaryForms.Limit (BinaryForms.images u) w) :
    ∃ f, Allowed L f ∧ w = f ∘ u := hi.allowed (by decide) hw

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} (h : Admissible L) :
    2 ≤ Segre.size L := Collision.admissible_size h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L M : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)}
    {x y : Classes [1,n,2]}
    (hr : Ranked rows) (he : L.Perm rows.flatten) (hx : Represents L x)
    (hy : Represents M y) : y ≤ x ↔ ∃ f, Allowed L f ∧ Dominates (joined rows f) M :=
  hr.regular_iff he hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {x y : Classes [1,n,2]} {x' y' : Classes [1,n,q]} {A B : Projection n 2}
    {L M : Segre.Blocks ℂ} (ha : SymSq.law A ∈ orbit x) (hb : SymSq.law B ∈ orbit y)
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) (px : DualPair x x') (py : DualPair y y') :
    y' ≤ x' ↔ ∃ f, Allowed L f ∧ Bounds A B L f :=
  polar_minor_iff ha hb h g hl hm px py

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L M : Segre.Blocks ℂ} {f : ℂ → ℂ}
    (h : Regular (tensor A) first) (g : Regular (tensor B) first)
    (hl : Records (op h) L) (hm : Records (op g) M) (hc : UpperBounds A B L f) :
    Bounds A B L f := (upper_bounds_iff h g hl hm).mp hc

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℂ} {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows)
    (he : L.Perm rows.flatten) (hm : Segre.valid M) (hs : Segre.size L = Segre.size M)
    (a : ℂ) (hd : Dominates (joined rows (fun _ ↦ a)) M) :
    (rootsOf L).image (fun _ ↦ a) = rootsOf M := hr.support he hm hs hd

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {u v : Vec 5} : TupleTest u v ↔ BinaryForms.Limit (BinaryForms.images u) v :=
  tuple_iff (by decide)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R : List (Segre.Blocks ℂ)} (hr : Ranked R) (f : ℂ → ℚ) :
    tails (mergeRows R f) 2 = tails R 2 := congrFun (hr.merge_tails f) 2

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (h : Dominates R.flatten S.flatten) (a : ℂ) :
    Segre.total (R.drop 2).flatten a ≤ Segre.total (S.drop 2).flatten a :=
  (hr.dominates_iff hs).mp h 2 a

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (h : Dominates R.flatten S.flatten) (he : tails R = tails S) :
    R.flatten.Perm S.flatten := hr.tails_perm hs h he

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) (h : y ≤ x) :
    tails R 1 ≤ tails S 1 := hr.tails_mono hs hx hy h 1

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} {u : Vec 5} (h : Roots L u) : u 4 ∈ rootsOf L :=
  tuple_support h 4

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y)
    (h : y ≤ x) (hc : (rootsOf R.flatten).card = (rootsOf S.flatten).card)
    (ht : tails R = tails S) : x = y := hr.equal hs hx hy h hc ht

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hL : (rootsOf L).card = 4) (hM : (rootsOf M).card = 3) : False := by
  have := support_loss hx hy h (by omega)
  omega

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {M : Segre.Blocks ℂ}
    (hy : Represents M y) (h : y ≤ x) :
    ∃ R, Ranked R ∧ Represents R.flatten x := interval_record hy h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) (h : y ≤ x)
    (hR : (rootsOf R.flatten).card = 5) (hS : (rootsOf S.flatten).card = 2)
    (ht : tails R = tails S) : y ⋖ x :=
  hr.collision_cover hs hx hy h (.inr ⟨by omega,hS⟩) ht

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) (h : y ⋖ x)
    (hc : (rootsOf S.flatten).card < (rootsOf R.flatten).card) :
    tails R 2 = tails S 2 := congrFun (hr.covBy_tails hs hx hy h hc) 2

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} (hL : Segre.valid L) (hc : (rootsOf L).card = 2) :
    Admissible L := admissible_of_two hL (by omega)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y)
    (hc : (rootsOf S.flatten).card = 1) : y ≤ x ↔ tails R ≤ tails S :=
  hr.single_iff hs hx hy hc

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) (h : y ⋖ x)
    (hR : 2 < (rootsOf R.flatten).card) (hS : (rootsOf S.flatten).card = 1) :
    False := by
  have := hr.root_step hs hx hy h (by omega)
  unfold RootStep at this
  omega

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) (hc : (rootsOf S.flatten).card < (rootsOf R.flatten).card) :
    y ⋖ x ↔ y ≤ x ∧ RootStep (rootsOf R.flatten).card (rootsOf S.flatten).card ∧
      tails R = tails S := hr.drop_iff hs hx hy hc

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (L N : Segre.Blocks ℚ) :
    Segre.profile (replaceLabel L N 2 3) 2 1 = Segre.profile N 3 1 := by
  simp [replace_profile]

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℂ} (hL : Segre.valid L) (h : Dominates L M) :
    Segre.size L ≤ Segre.size M := monotone_size hL h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf L).card = (rootsOf M).card) :
    ∃ f, (rootsOf L).image f = rootsOf M ∧ ∀ a ∈ rootsOf L,
      Segre.profile L a ≤ Segre.profile M (f a) := by
  obtain ⟨f,_,he,hf,_⟩ := aligned_profiles hx hy h hc
  exact ⟨f,he,hf⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x)
    (hc : (rootsOf L).card = (rootsOf M).card) :
    profileSum L (fun P ↦ P 2) ≤ profileSum M (fun P ↦ P 2) :=
  profileSum_mono hx hy h hc (fun _ _ h ↦ h 2)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℂ} (h : Move L M 0 1 3) : (0 : ℂ) ∈ rootsOf M :=
  move_root h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {a b c d : ℕ} (hab : a < b)
    (h : ∀ F : ℕ → ℕ, Monotone F → F a < F b → F c < F d) : c ≤ a ∧ b ≤ d :=
  separated_interval hab h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M N R : Segre.Blocks ℂ} (h : ProfileCover L M)
    (hl : Segre.valid L) (hn : Segre.valid N) (hr : Segre.valid R)
    (he : Segre.size L = Segre.size M)
    (hu : Segre.profile L 0 ≤ Segre.profile N 1 ∧ Segre.profile R 2 ≤ Segre.profile M 0)
    (hs : Segre.profile N 1 < Segre.profile R 2) :
    Segre.profile N 1 = Segre.profile L 0 :=
  (segment_endpoints h hl hn hr he hu hs).1

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : ProfileCover L M) :
    y ⋖ x := fixed_cover hx hy h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : Dominates L M) :
    y ⋖ x ↔ BlockCover L M := block_iff hx hy h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {R S : List (Segre.Blocks ℂ)} (hr : Ranked R) (hs : Ranked S)
    (hx : Represents R.flatten x) (hy : Represents S.flatten y) :
    y ⋖ x ↔ RegularEdge R S := hr.cover_iff hs hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {t : ℂ} (h : 1 + 2*t ≠ 0) :
    Segre.move 3 (-2) (-1) 1 (Segre.move 1 2 1 3 t) = t :=
  (reverse_move (show (1 : ℂ)*3-2*1 ≠ 0 by norm_num) h).2

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) :
    ∃ N, Represents N y ∧ rootsOf N ⊆ rootsOf L :=
  normalized_support hx hy h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (S : Finset ℚ) (s : S) :
    words S [none,none,some s] = [(s.val,3)] := rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℚ} {S : Finset ℚ} :
    (∃ w : Alphabet S 5, recordOf w = L) ↔
      Segre.valid L ∧ rootsOf L ⊆ S ∧ Segre.size L = 5 :=
  record_iff (by decide)

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x : Classes [1,5,2]} {L : Segre.Blocks ℂ} (hx : Represents L x)
    (hc : (rootsOf L).card = 2) : (regularBelow x).ncard ≤ 162 := by
  simpa [hc] using (regular_bound hx).2

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Segre.Blocks ℂ} (h : (rootsOf L).Nonempty) (f : ℂ → ℂ)
    (hf : Allowed L f) : DistinctTest L f :=
  (distinct_iff h).mpr ⟨f,hf,fun _ _ ↦ rfl⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Segre.Blocks ℂ} {f g : ℂ → ℂ} (h : Set.EqOn f g (rootsOf L)) :
    RecordBounds 7 L M f ↔ RecordBounds 7 L M g :=
  record_bounds_congr h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,5,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) :
    Compare 5 L M ∧ Compare 5 M L ↔ x = y := compare_eq hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (D : Lists 5) (z : regularBelow D.point) :
    ∃ p : Candidate D, (Collision.point D p).val = z.val := by
  obtain ⟨p,rfl⟩ := point_onto D z
  exact ⟨p,rfl⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {D : Lists 6} (p q : Candidate D) :
    Collision.node q ≤ Collision.node p ↔ Compare 6 (recordOf p.val) (recordOf q.val) :=
  node_le p q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {D : Lists 6} (p q : Candidate D) :
    Relation.ReflTransGen Arrow (Collision.node p) (Collision.node q) ↔
      Compare 6 (recordOf p.val) (recordOf q.val) := nodes_reach p q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {D : Lists 5} {x' : Classes [1,5,13]} (h : DualPair D.point x') :
    Nat.card (Nodes D) = (polarBelow x').ncard :=
  (polar_nodes_counts h).2.1

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} (hy : y ∉ SingularPencil.locus 6) :
    Relation.ReflTransGen Elementary x y ↔ y ≤ x := Collision.path_iff hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A B : Projection 5 2} (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    Fixed.Covers (pull A LinearMap.id w.toLinearMap) (pull B LinearMap.id w.toLinearMap) ↔
      Fixed.Covers A B := covers_change w

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A B : Projection 5 2} {x y : Classes [1,5,2]}
    (ha : law A ∈ orbit x) (hb : law B ∈ orbit y) (e : Fixed.Limit A B)
    (hy : y ∉ SingularPencil.locus 5) : Fixed.Covers A B ↔ y ⋖ x :=
  ordered_cover ha hb e hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {D : Projection 6 2} {S : Finset ℂ} {X : Σ _ : ℂ, ℕ}
    (g : Regular (tensor D) first) (hd : Function.Surjective D) (mode : ℂ → Bool)
    (hs : ∀ t, t ∈ S ↔ determinant D (Minors.point t (-1)) = 0)
    (hx : X ∈ queries D S) :
    ∃ U V : LocalTest.Fiber D, Fixed.Jump U V mode S X ∧ Fixed.Covers U.pencil V.pencil ∧
      V.algebraClass ⋖ U.algebraClass := query_edge (by decide) g hd mode hs hx

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {K : Type*} [Field K] [CharZero K] {l : K} :
    Chart.Good l ↔ Function.Injective (Chart.slopes l) := Chart.good_iff

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {u : Vec 4} (h : Function.Injective u) :
    ∃ (l : ℂ) (σ : Equiv.Perm (Fin 4)), Chart.Good l ∧
      (σ = 1 ∨ σ = Equiv.swap 0 1) ∧ BinaryForms.Mobius (u ∘ σ) (Chart.slopes l) :=
  Chart.normalize_finite h

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (t : Four.Parameter) : ∃ (x : ℂ) (h : Chart.Good x),
    Four.simple (Chart.good_iff.mp h) = Four.generic t := Chart.generic_normal t

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (x : ℂ) : (Chart.form x).I = Chart.p (x-1)/12 ∧
    (Chart.form x).J = Chart.q (x-1)/216 := ⟨Chart.form_I x,Chart.form_J x⟩

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {x : ℂ} (hx : Chart.Good x) (t : Four.Parameter) :
    Four.simple (Chart.good_iff.mp hx) = Four.generic t ↔ Chart.label x = t.val :=
  Chart.generic_iff hx t

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (x y : ℂ) : Chart.label (x+1) = Chart.label (y+1) ↔
    Chart.p x ^ 3 * Chart.q y ^ 2 = Chart.p y ^ 3 * Chart.q x ^ 2 := Chart.label_eq x y

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {a b : ℚ} (h : Chart.q a ≠ 0) :
    Chart.p a^3*Chart.q b^2 = Chart.p b^3*Chart.q a^2 ↔
      b^2 = a^2 ∨ b^2 = Chart.left a^2 ∨ b^2 = Chart.right a^2 := Chart.squares h

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {a : ℂ} (h : Chart.Good (a+1)) (hp : Chart.p a ≠ 0) (hq : Chart.q a ≠ 0) :
    Chart.left a^2 ≠ Chart.right a^2 := (Chart.separate h hp hq).2.2

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {a : ℚ} (h : Chart.Good (a+1)) :
    (Chart.mates a).ncard = if Chart.p a = 0 ∨ Chart.q a = 0 then 2 else 6 := by
  rw [(Chart.mates_count h).2]
  split_ifs <;> rfl

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (t : Four.Parameter) :
    (Chart.fiber t).ncard = if t.val = some 0 ∨ t.val = none then 2 else 6 :=
  (Chart.fiber_count t).2

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {n j : ℕ} (hj : 0 < j) (u : Vec n) (t : ℂ) :
    finrank ℂ (LinearMap.ker (Operator.shift (Diagonal.operator u) t ^ j)) = Fintype.card {i // u i = t} :=
  Diagonal.kernel_rank hj u t

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {n : ℕ} (u : Vec n) : Records (Diagonal.operator u) (Four.singles u) := Diagonal.record u

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {n : ℕ} (u : Vec n) : op (Diagonal.regular u) = Diagonal.operator u := Diagonal.ratio_eq u

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {n : ℕ} (u : Vec n) (x : Classes [1,n,2]) :
    SymSq.law (Diagonal.pencil u) ∈ orbit x ↔ Represents (Four.singles u) x := Diagonal.law_iff u x

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {n : ℕ} (u : Vec n) (i : Fin n) :
    SymSq.law (Diagonal.pencil u) (Diagonal.generator i) (Diagonal.generator i) =
      Diagonal.basic n 0 + (u i) • Diagonal.basic n 1 := by simp [Diagonal.products]

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {v : Vec 4} {t : Four.Parameter}
    (h : SymSq.law (Diagonal.pencil v) ∈ orbit (Four.generic t)) : Function.Injective v :=
  Diagonal.injective_of_generic h

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {x : ℂ} {t : Four.Parameter} :
    Chart.family x ∈ orbit (Four.generic t) ↔ x ∈ Chart.fiber t := Chart.family_iff

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {x : ℂ} : Chart.family x ∈ orbit (Four.discrete 3) ↔ ¬ Chart.Good x := Chart.bad_iff

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (x y : ℂ) : Chart.family x ∈ lawOrbit (Chart.family y) ↔ Chart.label x = Chart.label y :=
  Chart.family_orbit x y

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {c : Vec 4} {A B : Vec 2} (hc : ∀ i, c i ≠ 0)
    (hi : ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0) :
    Function.Bijective (Chart.change c A B) := Chart.change_bijective hc hi

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {c u : Vec 4} {A B : Vec 2} {w : ℂ}
    (h : ∀ i, Chart.directions A B w i = c i^2 • ![1,u i]) (z r : Vec 6) :
    Chart.change c A B (Pencil.law w z r) =
      SymSq.law (Diagonal.pencil u) (Chart.change c A B z) (Chart.change c A B r) :=
  Chart.change_product h z r

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {s u : Vec 4} {A B : Vec 2} {w : ℂ}
    (hi : ∀ a b : ℂ, a • A + b • B = 0 → a = 0 ∧ b = 0) (hs : ∀ i, s i ≠ 0)
    (h : ∀ i, Chart.directions A B w i = s i • ![1,u i]) :
    SymSq.law (Diagonal.pencil u) ∈ lawOrbit (Pencil.law w) := Chart.scaled_orbit hi hs h

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (w : ℂ) : lawOrbit (Pencil.law w) = lawOrbit (Chart.family (Chart.toSlope w)) :=
  Chart.companion_orbit w

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (w : ℂ) : Chart.Good (Chart.toSlope w) ↔ w ≠ 0 ∧ w ≠ 1 := Chart.to_good w

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {t : Four.Parameter} : -1 ∈ Chart.companionFiber t ↔ t.val = none := Chart.pole_mem t

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {t : Four.Parameter} (ht : t.val = none) :
    Chart.companionFiber t = {-1,1/2,2} := Chart.companion_harmonic ht

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (β : Law 6) : {w | Pencil.law w ∈ lawOrbit β}.ncard ≤ 6 ∧
    {x | Chart.family x ∈ lawOrbit β}.ncard ≤ 6 := ⟨(Chart.six_bound β).2.1,(Chart.six_bound β).2.2.2⟩

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (x : ℂ) (v z : Vec 6) :
    Chart.family x v z = Chart.family 0 v z + x • (Chart.family 1 v z - Chart.family 0 v z) :=
  Chart.family_apply x v z

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {k : Subfield ℂ} {t : Four.Parameter} {x : ℂ} (hx : x ∈ Chart.fiber t) (h : x ∈ k) :
    Chart.fiber t ⊆ (k : Set ℂ) := Chart.fiber_subset hx h

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {k : Subfield ℂ} {t : Four.Parameter} : Chart.Split k t ↔ Chart.fiber t ⊆ (k : Set ℂ) :=
  Chart.split_all

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (r : ℝ) : (∃ z, Chart.equation r z = 0) ↔ r ≤ -27/64 := Chart.real_root r

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (x y : ℂ) : Chart.label (x+1) = some y ↔ Chart.equation y x = 0 := Chart.finite_label x y

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {k : Subfield ℂ} {t : Four.Parameter} (h : Chart.Split k t) :
    Descent.HasForm k (Four.generic t) := h.form

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example (t : Four.Parameter) : Chart.Split Parameters.realBase t ↔
    t.val = none ∨ ∃ r : ℝ, t.val = some (r : ℂ) ∧ r < -27/64 := Chart.split_real t

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example {H : HF} {g : Vec 1 → Law (radicalDim H)}
    (hg : LawFamily H Set.univ g) : ModalityAtLeast H 1 := Chart.line_modality hg

open Module SymSq SymSq.Minors Segre Segre.Four Segre.Four.Chart RegularPencil Congruence in
example : LawFamily [1,4,2] (Set.univ : Set (Vec 1)) (fun z ↦ Pencil.law (z 0)) := Chart.companion_line

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {x : ℂ} (h : (scalarOrbit k x).Finite) :
    finrank k (IntermediateField.adjoin k {x}) = (scalarOrbit k x).ncard := (scalar_degree h).2

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {S : Set ℂ} (h : StableScalars k S) (hf : S.Finite)
    {E : IntermediateField k ℂ} (he : ∀ x ∈ S, IntermediateField.adjoin k {x} = E) :
    finrank k E ∣ S.ncard := h.degree_dvd hf he

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {S : Set ℂ} (h : StableScalars k S) (hf : S.Finite)
    {E : IntermediateField k ℂ} (hs : S ⊆ (E : Set ℂ)) (hp : Nat.Prime (finrank k E))
    (hn : ¬ finrank k E ∣ S.ncard) : ∃ x ∈ S, x ∈ k := h.prime_point hf hs hp hn

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example (k : Subfield ℂ) {x : ℂ} {t : Four.Parameter} (h : x ∈ Chart.fiber t) :
    IntermediateField.adjoin k {x} = Chart.slopeField k t := Chart.single_slope k h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} (h : t.val.getD 0 ∈ k) :
    Chart.degree k t ∣ 6 := Chart.degree_six h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example (t : Four.Parameter) : (Chart.squared t).ncard =
    if t.val = some 0 ∨ t.val = none then 1 else 3 := Chart.squared_count t

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {t : Four.Parameter} {r s : ℂ} (ht : t.val = some r) :
    Chart.cubic r s = 0 ↔ s ∈ Chart.squared t := Chart.cubic_iff ht

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {t : Four.Parameter} {r z : ℂ} (ht : t.val = some r) (hz : z+1 ∈ Chart.fiber t) :
    Chart.radical z ^ 2 = -27-64*r := Chart.radical_sq ht hz

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r) :
    Chart.Split k t ↔ Chart.SquareDelta k r ∧ Chart.HasCubicRoot k r := Chart.split_two ht

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {x : ℂ} (h : x^2 ∈ k) (hn : x ∉ k)
    {E : IntermediateField k ℂ} (he : x ∈ E) : 2 ∣ finrank k E := Chart.twice_dvd h hn he

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r)
    (hr : r ∈ k) (hd : Chart.SquareDelta k r) : Chart.degree k t ∣ 3 := Chart.degree_three ht hr hd

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r) (hr : r ∈ k) :
    Chart.HasCubicRoot k r ↔ Chart.degree k t = 1 ∨ Chart.degree k t = 2 :=
  Chart.root_degree_iff ht hr

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r) (hr : r ∈ k) :
    Chart.degree k t = (if Chart.SquareDelta k r then 1 else 2) *
      (if Chart.HasCubicRoot k r then 1 else 3) := Chart.finite_degree ht hr

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r x : ℂ} (ht : t.val = some r) (hr : r ≠ 0)
    (hx : x ∈ Chart.fiber t) (hs : Chart.squared t ⊆ (k : Set ℂ)) : x ∈ k :=
  Chart.squared_recover ht hr hx hs

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r) (hr : r ∈ k) :
    (Chart.cubicOver (⟨r,hr⟩ : k)).rootSet ℂ = Chart.squared t := Chart.cubic_roots ht hr

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} {r : ℂ} (ht : t.val = some r)
    (hr : r ∈ k) (hn : r ≠ 0) :
    Polynomial.IsSplittingField k (Chart.slopeField k t) (Chart.cubicOver (⟨r,hr⟩ : k)) :=
  Chart.cubic_splitting ht hr hn

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} (h : t.val.getD 0 ∈ k) :
    IsGalois k (Chart.slopeField k t) := Chart.slope_galois h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {S : Set ℂ} (h : StableScalars k S) (hf : S.Finite)
    {E : IntermediateField k ℂ} [FiniteDimensional k E] (hs : S ⊆ (E : Set ℂ))
    (he : IntermediateField.adjoin k S = E) : Function.Injective (h.action hf hs) :=
  h.faithful hf hs he

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {t : Four.Parameter} (h : t.val.getD 0 ∈ k) (hd : Chart.degree k t = 6) :
    Nonempty (Chart.SlopeAut k t ≃* Equiv.Perm (Fin 3)) := Chart.six_permutations h hd

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {m : ℤ} {y : ℚ} (h : y^3 + (m : ℚ)*(y-1)^2 = 0) :
    m = 0 ∨ m = -8 := Chart.rational_cases h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example (m : ℤ) : Chart.HasCubicRoot ⊥ (m/16) ↔ m = 0 ∨ m = -8 := Chart.integral_test m

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example (m : ℤ) : Chart.SquareDelta ⊥ (m/16) ↔ ∃ z : ℤ, z^2 = -27-4*m := Chart.integer_square m

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example : Chart.degree ⊥ (Chart.integralLabel 1) = 6 ∧
    Chart.degree ⊥ (Chart.integralLabel (Chart.cyclicIndex 0)) = 3 :=
  ⟨Chart.positive_six (by decide),Chart.negative_three 0⟩

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {u : Vec 4} {t : Four.Parameter} {k : Subfield ℂ} (h : Chart.Gives u t)
    (hs : StableScalars k (Set.range u)) : t.val.getD 0 ∈ k := h.rational hs

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {u : Vec 4} {t : Four.Parameter} {k : Subfield ℂ} (h : Chart.Gives u t)
    {σ : ℂ ≃+* ℂ} (hσ : Fixes (Chart.slopeField k t).toSubfield ∅ σ) :
    σ ∘ u ∈ BinaryForms.images u := h.fixed_match hσ

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {A B : Vec 3} (hA : Chart.tripleOf A) (hB : Chart.tripleOf B) (hn : A ≠ B) :
    (Chart.fixedFourth A B).Finite := Chart.fixed_finite hA hB hn

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {A : Vec 3} (hA : Function.Injective A) (t : Four.Parameter) :
    {x | Chart.Gives (Chart.fourth A x) t}.Finite := Chart.fourth_finite hA t

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {A : Vec 3} (hA : Function.Injective A) :
    (Chart.exceptional A).Finite := Chart.exceptional_finite hA

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {S : Set ℂ} (hs : StableScalars k S) (hc : S.ncard = 3) :
    (Chart.classesFor (IntermediateField.adjoin k S)).Infinite := Chart.infinite_classes hs hc

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {z : ℂ} (hz : z ≠ 0) (h : z^2 ∈ k) :
    (Chart.classesFor (IntermediateField.adjoin k {z})).Infinite := Chart.opposite_classes hz h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {E : IntermediateField k ℂ} :
    (Chart.classesFor E).Nonempty ↔ (Chart.classesFor E).Infinite := Chart.occurs_iff_infinite

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example (n : ℕ) : (Chart.degreeClasses ⊥ n).Infinite ↔ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 6 :=
  Chart.rational_infinite n

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {S : Set ℂ} (hs : StableScalars k S) (hf : S.Finite) :
    ∃ p : Polynomial k, p.Monic ∧ p.Separable ∧ p.natDegree = S.ncard ∧ p.rootSet ℂ = S :=
  hs.polynomial hf

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {E : IntermediateField k ℂ} :
    (Chart.classesFor E).Nonempty ↔ Chart.CubicField E := Chart.cubic_occurs

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {E : IntermediateField k ℂ} (h : Chart.CubicField E) :
    ∃ f : k → Four.Parameter, (∀ x, f x ∈ Chart.parametersFor E) ∧
      ∀ t, (f ⁻¹' {t}).Finite := Chart.field_line h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {E : IntermediateField k ℂ} (h : Chart.CubicField E) :
    Nonempty (Chart.classesFor E ≃ k) := Chart.field_cardinality h

open scoped Classical in
open Module Parameters Segre Segre.Four Segre.Four.Chart in
example {k : Subfield ℂ} {E : IntermediateField k ℂ} (h : Chart.CubicField E) :
    Nonempty (Chart.polarClassesFor E ≃ k) := Chart.polar_cardinality h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℂ} (ht : Collision.Thin L) (hv : valid L) (hs : size L = size M) :
    Dominates L M ↔ total L = total M := ht.dominates hv hs

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {L M : Blocks ℂ} (ht : Collision.Thin L)
    (hx : Represents L x) (hy : Represents M y) :
    y ≤ x ↔ ∃ f, Allowed L f ∧ total (relabel L f) = total M := ht.regular_iff hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {u : Vec n} (hu : Function.Injective u) (t : ℂ) :
    total (Four.singles u) t ≤ 1 := reduced_total hu t

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (L : Blocks ℂ) (a b c : ℂ) :
    total (relabel L (BinaryForms.exception a b c)) = weights (size L) (total L a) b c :=
  exception_total L a b c

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x y : Classes [1,n,2]} {M : Blocks ℂ} (hx : Represents (Four.singles u) x)
    (hy : Represents M y) : y ≤ x ↔ x = y ∨ TwoWeights n 1 M := simple_le hn hu hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} (hp : 0 < m) (hl : m < n) {y : Classes [1,n,2]} {M : Blocks ℂ}
    (hy : Represents M y) : y ≤ cyclicPair hp hl ↔ TwoWeights n m M := pair_le hp hl hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 3 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x y : Classes [1,n,2]} (hx : Represents (Four.singles u) x)
    (hy : y ∉ SingularPencil.locus n) : y ⋖ x ↔ y = firstPair hn := simple_cover hn hu hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {K : Type*} {L M : Blocks K} :
    L.Perm M ↔ ∀ t, parts L t = parts M t := parts_iff

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} (P : Nat.Partition m) (t a : ℂ) :
    total (atLabel a P) t = if a = t then m else 0 := label_total a P t

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} (P : Nat.Partition m) (a : ℂ) :
    Admissible (atLabel a P) ↔ P ≠ columnPartition m := label_admissible a P

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (P : NonColumn n) : Represents (atLabel 0 P.val) (oneNode P) := one_rep P

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : Function.Injective (oneNode (n := n)) := one_injective n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (P P' : Nat.Partition m)
    (Q Q' : Nat.Partition r) :
    duoNode hm hr rfl P Q = duoNode hm hr rfl P' Q' ↔
      (P = P' ∧ Q = Q') ∨ (P.parts = Q'.parts ∧ Q.parts = P'.parts) := duo_eq_iff hm hr rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} (hm : 0 < m) (P Q : Nat.Partition m) :
    unorderedPair hm rfl s(P,Q) = duoNode hm hm rfl P Q := unordered_apply hm rfl P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {L : Blocks ℂ} {a : ℂ} (hx : Represents L x)
    (he : ∀ t, total L t = if a = t then n else 0) :
    ∃ S : NonColumn n, x = oneNode S := recover_one hx he

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    Disjoint (Set.range (oneNode (n := m+r)))
      (Set.range (Function.uncurry (duoNode hm hr rfl))) := pair_disjoint hm hr rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : (Set.range (oneNode (n := n))).ncard = partCount n - 1 := one_count n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    (regularBelow (cyclicPair hm (by omega : m < m+r))).ncard =
      partCount (m+r) - 1 + pairCount m r := cyclic_count hm hr rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 3 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x : Classes [1,n,2]} (hx : Represents (Four.singles u) x) :
    (regularBelow x).ncard = partCount n + partCount (n-1) := simple_count hn hu hx

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : partCount n = (listed n).card := partCount_eq n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (t : Four.Parameter) : (regularBelow (Four.generic t)).ncard = 8 := generic_count t

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} (P : Nat.Partition m) (a : ℂ) (c : ℕ) :
    total ((rowsAt a (descending P)).drop c).flatten a = partTail P c := partTail_eq a P c

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R S : List (Blocks ℂ)} (hr : Ranked R) (hs : Ranked S) (a b : ℂ) :
    profile R.flatten a ≤ profile S.flatten b ↔
      ∀ c, total (R.drop c).flatten a ≤ total (S.drop c).flatten b := hr.local_iff hs

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (P : Nat.Partition m) (Q : Nat.Partition r) :
    partProfile P ≤ partProfile Q ↔ partTail P ≤ partTail Q := partProfile_iff P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} {P : Nat.Partition m} {Q : Nat.Partition r} {R : List (Blocks ℂ)}
    (hr : Ranked R) (hm : 0 < m) (hq : 0 < r) (he : (atPair 0 1 P Q).Perm R.flatten) :
    tails R = partTail P + partTail Q := hr.duo_tail hm hq he

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (P Q : NonColumn n) : oneNode Q ≤ oneNode P ↔ partTail P.val ≤ partTail Q.val :=
  one_order P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (P : Nat.Partition m) (Q : Nat.Partition r)
    (S : NonColumn (m+r)) : oneNode S ⋖ duoNode hm hr rfl P Q ↔
      partTail P + partTail Q = partTail S.val := cross_cover hm hr rfl P Q S

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (l k : List ℕ) (c : ℕ) : (addRows l k).drop c = addRows (l.drop c) (k.drop c) :=
  addRows_drop l k c

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (P : Nat.Partition m) (Q : Nat.Partition r) :
    partTail (sumPartition rfl P Q) = partTail P + partTail Q := tail_add rfl P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (P : Nat.Partition m) (Q : Nat.Partition r) :
    oneNode (combined hm hr rfl P Q) ⋖ duoNode hm hr rfl P Q := combined_arrow hm hr rfl P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (m : ℕ) : Function.Injective (partTail (m := m)) := partTail_injective m

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Type*} [PartialOrder A] {g : A → Blocks ℂ} {p q : A}
    (hg : FixedTotals n g) : ProfileCover (g p) (g q) ↔ q ⋖ p := hg.profile_cover

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (P Q : NonColumn n) :
    oneNode Q ⋖ oneNode P ↔ partitionEdge P.val Q.val := one_arrow P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
open scoped Segre.Collision.PartitionOrder in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) {P P' : Nat.Partition m} {Q Q' : Nat.Partition r}
    (h : P' ≤ P) (k : Q' ≤ Q) : duoNode hm hr rfl P' Q' ⋖ duoNode hm hr rfl P Q ↔
      (partitionEdge P P' ∧ Q' = Q) ∨ (partitionEdge Q Q' ∧ P' = P) :=
  product_cover hm hr rfl h k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} (hm : 0 < m) (P Q : Nat.Partition m) :
    duoNode hm hm rfl P Q = duoNode hm hm rfl Q P := duo_swap hm rfl P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (P P' : Nat.Partition m) (Q Q' : Nat.Partition r) :
    duoNode hm hr rfl P' Q' ≤ duoNode hm hr rfl P Q ↔
      (partTail P ≤ partTail P' ∧ partTail Q ≤ partTail Q') ∨
      (partTail P ≤ partTail Q' ∧ partTail Q ≤ partTail P') :=
  duo_order hm hr rfl P P' Q Q'

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
open scoped Segre.Collision.PartitionOrder in
example {m : ℕ} (hm : 0 < m) (P Q P' Q' : Nat.Partition m) :
    duoNode hm hm rfl P' Q' ⋖ duoNode hm hm rfl P Q ↔
      (P',Q') ⋖ (P,Q) ∨ (Q',P') ⋖ (P,Q) := unordered_arrow hm rfl P Q P' Q'

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A B : Type*} [PartialOrder A] [PartialOrder B] (g : A → B) (hi : Function.Injective g)
    (hc : ∀ x y, g y ⋖ g x ↔ y ⋖ x) : inside (Set.range g) = Nat.card (Edges A) :=
  count_inside g hi hc

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Type*} [PartialOrder A] {S T : Set A} (h : ∀ x ∈ S, ∃! y, y ∈ T ∧ y ⋖ x) :
    (Collision.arrows S T).ncard = S.ncard := across_count h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (A B : Type*) [PartialOrder A] [PartialOrder B] [Finite A] [Finite B] :
    Nat.card (Edges (A × B)) = Nat.card (Edges A) * Nat.card B + Nat.card A * Nat.card (Edges B) :=
  product_count A B

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A B : Type*} [PartialOrder A] [PartialOrder B] {g : A → A → B}
    (he : ∀ a b c d, g a b = g c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c))
    (hc : ∀ a b c d, g c d ⋖ g a b ↔ (c,d) ⋖ (a,b) ∨ (d,c) ⋖ (a,b)) :
    inside (Set.range (Function.uncurry g)) = Nat.card (Edges A) * Nat.card A :=
  exchange_count he hc

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    inside (Set.range (Function.uncurry (duoNode hm hr rfl))) = pairEdges m r :=
  duo_edges hm hr rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
open scoped Segre.Collision.PartitionOrder in
example {n : ℕ} (hn : 2 ≤ n) (P : Nat.Partition n) :
    columnPartition n ⋖ P ↔ P = nearColumn hn := column_edge hn P

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Type*} [PartialOrder A] [Finite A] {x y : A} (hx : ∀ a, x ≤ a)
    (hy : ∀ a, x ⋖ a ↔ a = y) : inside {a | a ≠ x} + 1 = Nat.card (Edges A) :=
  count_delete_bottom hx hy

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) : inside (Set.range (oneNode (n := n))) + 1 = partEdges n :=
  one_edges hn

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    inside (regularBelow (cyclicPair hm (by omega : m < m+r))) =
      partEdges (m+r) - 1 + pairEdges m r + pairCount m r := cyclic_edges hm hr rfl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 3 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x : Classes [1,n,2]} (hx : Represents (Four.singles u) x) :
    inside (regularBelow x) = partEdges n + partEdges (n-1) + partCount (n-1) :=
  simple_edges hn hu hx

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {x : Classes [1,n,2]} {x' : Classes [1,n,q]} (hx : DualPair x x') :
    (polarBelow x').ncard = (regularBelow x).ncard ∧
      inside (polarBelow x') = inside (regularBelow x) := polar_numbers hx

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (P Q : Nat.Partition n) :
    partitionEdge P Q ↔ ∃ q p, Transfer P q p ∧ MovesTo P Q q p := transfer_iff P Q

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n p q : ℕ} {P : Nat.Partition n} (h : Transfer P q p) :
    ∃ Q, MovesTo P Q q p := h.realize

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q r p : ℕ} {P : Nat.Partition n} (h : Transfer P q p) (k : Transfer P r p) :
    q = r := h.unique_lower k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : partEdges n = ∑ k ∈ Finset.range n, Nat.card (MarkedPart n k) :=
  partEdges_sum n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) {D : Multiset ℕ} (hd : ∀ i ∈ D, 0 < i) :
    Nat.card (Containing n D) = shiftCount n D.sum := prescribed_count n hd

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n k : ℕ) : Nat.card (AtPair n k) = shiftCount n (2*k+1) := atPair_count n k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n k : ℕ) : Nat.card (AtTriple n (k+1)) = shiftCount n (3*(k+1)) := triple_succ n k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n k : ℕ) : Nat.card (MarkedPart n k) + Nat.card (AtPair n k) =
    Nat.card (AtSize n k) + Nat.card (AtTriple n k) := marked_balance n k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : ∑ k ∈ Finset.range n, Nat.card (AtTriple n k) =
    ∑ k ∈ Finset.range n, shiftCount n (3*(k+1)) := triple_shifts n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : partEdges n = edgeSum n := partition_edge_formula n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : restricted 1 n = partCount n := restricted_one n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k n : ℕ} (hk : 0 < k) (h : k ≤ n) :
    restricted k n = restricted (k+1) n + restricted k (n-k) := restricted_rec hk h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (a : Array ℕ) (k i : ℕ) : (countRow a k i).size = i := countRow_size a k i

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m n : ℕ} (hm : m ≤ n) : (countTable n).getD m 0 = partCount m := table_spec hm

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m n : ℕ} (hm : m ≤ n) : tableEdges (countTable n) m = partEdges m := tableEdges_spec hm

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m n : ℕ} (hm : 0 < m) (hl : m < n) : pairStats n m =
    ((regularBelow (cyclicPair hm hl)).ncard,inside (regularBelow (cyclicPair hm hl))) :=
  pairStats_spec hm hl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x : Classes [1,n,2]} (hx : Represents (Four.singles u) x) :
    simpleStats n = ((regularBelow x).ncard,inside (regularBelow x)) := simpleStats_spec hn hu hx

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (t : Four.Parameter) :
    (regularBelow (Four.generic t)).ncard = 8 ∧ inside (regularBelow (Four.generic t)) = 9 :=
  generic_numbers t

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : (Collision.names n).Nodup := names_nodup n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q p : ℕ} {P Q : Nat.Partition n} (h : MovesTo P Q q p) :
    moveName (descending P) q p = descending Q := h.name

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {P Q : Nat.Partition n} :
    descending Q ∈ children (descending P) ↔ partitionEdge P Q := child_iff

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (l k : List ℕ) : pairKey l k = pairKey k l := pairKey_comm l k

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) : (oneKeys n).Nodup := oneKeys_nodup n

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (m r : ℕ) : (duoKeys m r).Nodup := duoKeys_nodup m r

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n m : ℕ) : (cyclicKeys n m).Nodup := cyclicKeys_nodup n m

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) (z : RegKey) : (lowerKeys n z).Nodup := lowerKeys_nodup n z

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hs : m+r = n)
    (P : Nat.Partition m) (Q : Nat.Partition r) (z : RegKey) :
    z ∈ nextPairs (descending P) (descending Q) ↔
      ∃ P' Q', duoNode hm hr hs P' Q' ⋖ duoNode hm hr hs P Q ∧ z = duoKey P' Q' :=
  mem_duoNeighbors hm hr hs

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (S : NonColumn n) (z : RegKey) :
    z ∈ lowerKeys n (singleKey S) ↔ ∃ T, oneNode T ⋖ oneNode S ∧ z = singleKey T :=
  lower_single

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {ks : List RegKey} (D : KeyModel x ks) :
    Function.Injective D.code := D.inj

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} (hm : 0 < m) (hl : m < n) :
    Nonempty (KeyModel (cyclicPair hm hl) (cyclicKeys n m)) := ⟨(cyclicKeyModel hm hl).choose⟩

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n m : ℕ) : RegKey.simple ∉ cyclicKeys n m := simple_fresh n m

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) {u : Vec n} (hu : Function.Injective u)
    {x : Classes [1,n,2]} (hx : Represents (Four.singles u) x) :
    Nonempty (KeyModel x (simpleKeys n)) := simpleKeyModel hn hu hx

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) (ks : List RegKey) : (regularRows n ks).map Prod.fst = ks := regularRows_keys n ks

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {ks : List RegKey} (D : KeyModel x ks) :
    keySizes n ks = ((regularBelow x).ncard,inside (regularBelow x)) := D.lengths

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {ks : List RegKey} (D : KeyModel x ks)
    (a b : regularBelow x) : keyPath n ks (D.code a) (D.code b) ↔ b.val ≤ a.val := D.path a b

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} (hm : 0 < m) (hl : m < n) :
    DiagramCorrect (cyclicPair hm hl) (cyclicKeys n m) (pairStats n m) :=
  cyclicDiagram_correct hm hl

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {x : Classes [1,n,2]} {x' : Classes [1,n,q]} {ks : List RegKey}
    (D : KeyModel x ks) (h : DualPair x x') :
    keySizes n ks = ((polarBelow x').ncard,inside (polarBelow x')) := (D.polar h).1

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example : lowerKeys 6 (topKey 6 3) = [.one [6],.duo [2,1] [3]] := equal_pair_row

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : readRegular c.args = some c := c.read_args

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : ∃ x : Classes [1,c.size,2], c.Source x := c.realized

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : keySizes c.size c.keys = c.counts := c.sizes

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : c.vertices = c.keys.map RegKey.write := c.vertices_eq

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : (c.vertices.length,c.edges.length) = c.counts := c.lengths

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) (z w : RegKey) :
    c.reaches z.write w.write ↔ keyPath c.size c.keys z w := c.lift_path z w

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) : c.top ∈ c.keys := c.top_mem

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) {x : Classes [1,c.size,2]} (h : c.Source x) :
    WrittenDiagram c x (regularBelow x) := RegCommand.written h

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : RegCommand) {q : ℕ} {x : Classes [1,c.size,2]} {x' : Classes [1,c.size,q]}
    (hx : c.Source x) (h : DualPair x x') :
    WrittenDiagram c x' (polarBelow x') := (RegCommand.polar_output hx h).2

open Module SymSq SymSq.Minors Segre Segre.Collision Segre.Deformation RegularPencil Congruence in
example (t : Four.Parameter) :
    WrittenDiagram simpleFour (Four.generic t) (regularBelow (Four.generic t)) :=
  generic_written t

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic) (a : ℂ[X]) :
    residue (hp.mul hq) (AdjoinRoot.mk (p*q) (a*q)) = residue hp (AdjoinRoot.mk p a) :=
  residue_multiple hp hq a

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q u v a : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : u*q+v*p = 1) (ha : a.natDegree+1 < p.natDegree+q.natDegree) :
    residue hp (AdjoinRoot.mk p (u*a)) = residue hq (AdjoinRoot.mk q (-v*a)) :=
  residue_equal hp hq h ha

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p a : ℂ[X]} (hp : p.Monic) (h : IsUnit (AdjoinRoot.mk p a)) :
    Function.Injective (weighted hp a) := weighted_injective hp h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q u v : ℂ[X]} (h : u*q+v*p = 1) (hq : q.Monic) (x : AdjoinRoot q) :
    AdjoinRoot.mk p q * embedShort p u hq x = AdjoinRoot.mk p (short hq x) :=
  recover_short h hq x

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q u v a : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (h : u*q+v*p = 1) (ha : a.natDegree+q.natDegree ≤ p.natDegree) (x y : AdjoinRoot q) :
    weighted hp q (times p a (embedShort p u hq x)) (embedShort p u hq y) =
      weighted hq (-v) (times q a x) y := compress_moment hp hq h ha x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m r k : ℕ} {A : Projection n k} {B : Projection m k} {Y : Projection r k}
    (h : Compression.Cut A B) (g : Compression.Cut B Y) : Compression.Cut A Y := h.trans g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {A B : Projection n k} : Compression.Cut A B ↔ SymSq.Fixed.Limit A B :=
  cut_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {p a : ℂ[X]} (hp : p.Monic) (ha : IsUnit (AdjoinRoot.mk p a))
    (e : Vec n ≃ₗ[ℂ] AdjoinRoot p) : Regular (tensor (display hp a e)) first :=
  display_regular hp ha e

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {L : Blocks ℂ} {a : ℂ[X]} (h : valid L)
    (ha : IsUnit (AdjoinRoot.mk (Compression.poly L) a))
    (e : Vec n ≃ₗ[ℂ] AdjoinRoot (Compression.poly L)) :
    SymSq.Fixed.Has (display (poly_monic L) a e) (pack L) := packed_display h ha e

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} {L M : Blocks ℂ}
    (ha : SymSq.Fixed.Has A L) (hb : SymSq.Fixed.Has B M) (ht : Thin L) (hs : Thin M)
    (h : IsCoprime (Compression.poly L) (Compression.poly M)) (hd : m < n) :
    ∃ f : Vec m →ₗ[ℂ] Vec n, Function.Injective f ∧ B = pull A f LinearMap.id :=
  exact_compression ha hb ht hs h hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L M : Blocks ℂ} (hs : ∀ t ∈ rootsOf L, t ∉ rootsOf M) :
    IsCoprime (Compression.poly L) (Compression.poly M) := separated_poly hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L) (t : ℂ) :
    Regular (tensor A) (atSlope t) ↔ t ∉ rootsOf L := off_support ha t

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} {L : Blocks ℂ}
    (ha : SymSq.Fixed.Has A L) (ht : Thin L) (h : RegularAway (rootsOf L) B)
    (hd : m < n) : Compression.Cut A B := cut_away ha ht h hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} (B D : Projection n k) : Arc (fun t ↦ B - t • D) := line_arc B D

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (S : Finset ℂ) (B : Projection n 2) :
    ∃ D : Projection n 2, ∀ᶠ t : ℂ in Filter.cofinite, RegularAway S (B - t • D) :=
  away_direction S B

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L)
    (ht : Thin L) (hd : m < n) (B : Projection m 2) : Compression.Cut A B :=
  every_cut ha ht hd B

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (ht : Thin L) (hy : activeDim y < n) : y ∈ SingularPencil.locus n ∧ y < x :=
  inactive_below hx ht hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 5 ≤ n) (t : Four.Parameter) {y : Classes [1,n,2]} :
    y < padded hn (Four.generic t) ↔ y ≤ padded hn (Four.discrete 1) := padded_under hn t

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example (x : Classes [1,4,2]) : (Set.Iic x).Finite := small_ideal le_rfl x

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (ht : Thin L) : (Set.Iic x).Finite ↔ n ≤ 4 := ideal_finite_iff hx ht

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} (A B : Projection n k) : law (A+B) = law A + law B := law_sum A B

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m r k : ℕ} {F : ℂ → Projection r k} (h : Arc F)
    (C : Projection m k) (w : Vec m →ₗ[ℂ] Vec r) :
    Arc (fun t ↦ C + pull (F t) w LinearMap.id) := affine_arc h C w

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} (A B C : Projection n k) :
    Arc (fun t : ℂ ↦ A + t • B + t^2 • C) := quadratic_arc A B C

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m k : ℕ} {A : Projection n k} {B : Projection m k} (U W V : Vec m →ₗ[ℂ] Vec n)
    (h : ∀ x y, tensor A (U x) (U y) = 0) (g : ∀ x y, tensor A (U x) (W y) = 0)
    (e : ∀ x y, tensor B x y = tensor A (U x) (V y) + tensor A (U y) (V x) +
      tensor A (W x) (W y)) : Compression.Cut A B := cut_laurent U W V h g e

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q a b : ℂ[X]} {k : ℕ} (hp : p.Monic) (hd : p.natDegree = q.natDegree + 2*k + 1)
    (ha : a.natDegree < k) (hb : b.natDegree < k) :
    productPair hp q (AdjoinRoot.mk p a) (AdjoinRoot.mk p b) = 0 := short_isotropic hp hd ha hb

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q : ℂ[X]} (hp : p.Monic) (h : IsUnit (AdjoinRoot.mk p q)) :
    ∃ z : ℂ → AdjoinRoot p, ∀ (t : ℂ) (a : ℂ[X]), a.natDegree + 1 < p.natDegree →
      productPair hp q (AdjoinRoot.mk p a) (z t) = a.eval t • ray t := evaluation_vectors hp h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} {t : Vec k} {d : ℂ} (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (i : Fin k) : (Compression.node t i).eval d ≠ 0 := node_nonzero ht hd i

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p q u v : ℂ[X]} {k : ℕ} {t : Vec k} {d : ℂ} (hp : p.Monic) (hq : q.Monic)
    (h : u*q+v*p = 1) (hn : p.natDegree = q.natDegree+2*k+1) (ht : Function.Injective t)
    (hd : ∀ i, d ≠ t i) : ∃ (U : Fin k → AdjoinRoot p) (Z : AdjoinRoot p),
      ∀ i, productPair hp q (U i) Z = ray d := by
  obtain ⟨U,_,Z,_,_,_,hz⟩ := cross_vectors hp hq h hn ht hd
  exact ⟨U,Z,hz⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} (t : Vec k) (d : ℂ) (b a : Vec k) (c : ℂ) :
    Compression.cross t d b a c = ∑ i, b i • (a i • ray (t i) - c • ray d) := rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {t : Vec k} {d : ℂ} {α β : Vec n →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec n)}
    {B : Projection n 2} (h : CrossBlock B t d α β γ) (x y : Vec n) :
    tensor B x y = Compression.cross t d (β x) (α y) (γ y) +
      Compression.cross t d (β y) (α x) (γ x) := h x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m k r : ℕ} {A : Projection n 2} {B : Projection m 2}
    {α β : Vec m →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec m)} {L : Blocks ℂ} {t : Vec k} {d : ℂ}
    (ha : SymSq.Fixed.Has A L) (hL : Thin L) (hn : n = r + 2*k + 1)
    (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (hb : CrossBlock B t d α β γ)
    {D : Projection r 2} {M : Blocks ℂ} (hD : SymSq.Fixed.Has D M)
    (hs : ∀ s ∈ rootsOf L, s ∉ rootsOf M) (w : Vec m →ₗ[ℂ] Vec r) :
    Compression.Cut A (B + pull D w LinearMap.id) :=
  cross_separated ha hL hn ht hd hb hD hs w

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m k r : ℕ} {A : Projection n 2} {B : Projection m 2}
    {α β : Vec m →ₗ[ℂ] Vec k} {γ : Dual ℂ (Vec m)} {L : Blocks ℂ} {t : Vec k} {d : ℂ}
    (ha : SymSq.Fixed.Has A L) (hL : Thin L) (hn : n = r + 2*k + 1)
    (ht : Function.Injective t) (hd : ∀ i, d ≠ t i) (hb : CrossBlock B t d α β γ)
    (D : Projection r 2) (w : Vec m →ₗ[ℂ] Vec r) :
    Compression.Cut A (B + pull D w LinearMap.id) := cross_cut ha hL hn ht hd hb D w

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (φ : ℂ → Vec n) : ∃ (k : ℕ) (t c : Vec k) (d : ℂ),
    Function.Injective t ∧ (∀ i, d ≠ t i) ∧ (∀ i, c i ≠ 0) ∧
    LinearIndependent ℂ (fun i ↦ c i • φ (t i)) ∧ φ d = -∑ i, c i • φ (t i) :=
  independent_relation φ

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {b : Fin k → Dual ℂ (Vec n)} (h : LinearIndependent ℂ b) :
    Function.Surjective (LinearMap.pi b) := coordinates_surjective h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example (s t : ℂ) : atSlope s (ray t) = t-s := atSlope_ray s t

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Projection n 2} (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (t : Vec k) (d : ℂ) (ξ : Fin k → Vec n) (z : Vec n)
      (β : Vec n →ₗ[ℂ] Vec k), Compression.Frame B t d ξ z β := frame_exists hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β) (i : Fin k) : β (ξ i) = 0 := h.row_zero i

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β) (p : Vec k × ℂ) : β (rowMap ξ z p) = 0 := h.kills p

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β) : Function.Injective (rowMap ξ z) := h.injective

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {J : (Vec k × ℂ) →ₗ[ℂ] Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} (hp : ∀ p, P (J p) = p) (hb : Function.Surjective β)
    (hj : ∀ p, β (J p) = 0) : n = finrank ℂ (LinearMap.ker (P.prod β)) + 2*k + 1 :=
  nested_dimension hp hb hj

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {J : (Vec k × ℂ) →ₗ[ℂ] Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (hi : Function.Injective J) (hb : Function.Surjective β) (hj : ∀ p, β (J p) = 0) :
    ∃ (r : ℕ) (P : Vec n →ₗ[ℂ] Vec k × ℂ) (ι : Vec r →ₗ[ℂ] Vec n)
      (π : Vec n →ₗ[ℂ] Vec r), Compression.Complement J β P ι π := complement_exists hi hb hj

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k n : ℕ} (v : Fin k → Vec n) (i : Fin k) :
    Compression.combine v (basisVector i) = v i := combine_basis v i

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k n : ℕ} (t : Vec k) (d : ℂ) (β α : Vec n →ₗ[ℂ] Vec k) (γ : Dual ℂ (Vec n))
    (x y : Vec n) : crossMap t d β α γ x y = Compression.cross t d (β x) (α y) (γ y) :=
  crossMap_apply ..

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {s t : ℂ} {v : Vec 2} (h : s = t → atSlope s v = 0) :
    v = Compression.component s t v • ray s + Compression.component t s v • ray t :=
  resolve_rays h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} {t : Vec k} {d : ℂ} (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (D : Fin k → Fin k → Vec 2) (hs : ∀ i j, D i j = D j i) :
    ∃ (a : Fin k → Vec k) (c : Vec k), ∀ i j, D i j =
      (a j i • ray (t i) - c j • ray d) + (a i j • ray (t j) - c i • ray d) :=
  cross_matrix ht hd D hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {v : Vec 2} {s c d : ℂ} (h : atSlope s v = c * (s-d)) :
    v = (first v + c) • ray s - c • ray d := adjusted_ray h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} (B : Projection n 2) (H : Projection r 2) (w : Vec n →ₗ[ℂ] Vec r)
    (x y : Vec n) : tensor (B - pull H w LinearMap.id) x y =
      tensor B x y - tensor H (w x) (w y) := tensor_sub_pull B H w x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β)
    {r : ℕ} {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
    {π : Vec n →ₗ[ℂ] Vec r} (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (x y : Vec n) (hx : β x = 0) (hy : β y = 0) :
    tensor B x y = tensor (pull B ι LinearMap.id) (π x) (π y) := h.kernel_pair hp x y hx hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β)
    {r : ℕ} {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
    {π : Vec n →ₗ[ℂ] Vec r} (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (hr : ∀ i, Regular (tensor (pull B ι LinearMap.id)) (atSlope (t i))) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r), ∃ α γ,
      CrossBlock (B - pull (pull B ι LinearMap.id) w LinearMap.id) t d α β γ :=
  h.split hp hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k}
    (h : Compression.Frame B t d ξ z β)
    {r : ℕ} {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n}
    {π : Vec n →ₗ[ℂ] Vec r} (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (H : Projection r 2) :
    Compression.Frame (remainderPair B ι π + pull H π LinearMap.id) t d ξ z β :=
  h.replace hp H

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L)
    (ht : Thin L) (hs : SingularPencil.Singular B) : SymSq.Fixed.Limit A B :=
  singular_limit ha ht hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (B : Projection n 2) : SingularPencil.Singular B ↔ Minors.determinant B = 0 :=
  singular_det B

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L)
    (ht : Thin L) : SymSq.Fixed.Limit A B ↔
      ∃ c : ℂ, c • Minors.determinant A = Minors.determinant B :=
  Compression.determinant_iff ha ht

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2} (ha : CyclicSystem A) :
    SymSq.Fixed.Limit A B ↔ Minors.system B n ≤ Minors.system A n := ha.top

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (ht : Thin L) (hy : y ∈ SingularPencil.locus n) : y < x := Compression.singular_below hx ht hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {u : Vec n} (hn : 3 ≤ n)
    (hu : Function.Injective u) (hx : Segre.Represents (Four.singles u) x) :
    y ⋖ x ↔ y = firstPair hn := Compression.simple_arrow hn hu hx

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {u : Vec n} (hn : 3 ≤ n)
    (hu : Function.Injective u) (hx : Segre.Represents (Four.singles u) x)
    {v : Vec n} (hv : Function.Injective v) (hy : Segre.Represents (Four.singles v) y)
    (h : x ≠ y) : Set.Iic x ∩ Set.Iic y = Set.Iic (firstPair hn) :=
  simple_intersection hn hu hv hx hy h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {u : Vec n} (hu : Function.Injective u)
    (hx : Segre.Represents (Four.singles u) x) : IsMax x := simple_maximal hu hx

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x y : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (hy : Segre.Represents (pack L) y) : x < y ↔ ¬Thin L := packed_strict hx hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (hc : (rootsOf L).card = 1) : TwoWeights n 1 L := one_weight hx hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} {L : Blocks ℂ} (hx : Segre.Represents L x)
    (hn : 3 ≤ n) (hc : (rootsOf L).card ≤ 2) :
    ∃ (y : Classes [1,n,2]) (M : Blocks ℂ),
      Segre.Represents M y ∧ Thin M ∧ (rootsOf M).card = 3 ∧ x < y := above_small hn hx hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} (hn : 2 ≤ n) :
    IsMax x ↔ ∃ L, Segre.Represents L x ∧ Thin L ∧ min 3 n ≤ (rootsOf L).card :=
  Compression.maximal_iff hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m q : ℕ} {A : Projection n q} {B : Projection m q} (h : Compression.Cut A B)
    (j : ℕ) : Minors.system B j ≤ Minors.system A j := h.inclusion j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L)
    {m : ℕ} {D : Projection m 2} (hm : m ≤ n) (hd : RegularAway (rootsOf L) D)
    (h : Compression.Cut A D) (t : ℂ) : Segre.profile L t 1 ≤ n-m := cut_bound ha hm hd h t

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : Blocks ℂ} (hv : valid L) : Thin L ↔ ∀ t, Segre.profile L t 1 ≤ 1 := thin_iff hv

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L)
    {m : ℕ} (hm : n = m+1) : (∀ D : Projection m 2, Compression.Cut A D) ↔ Thin L :=
  hyperplane_iff ha hm

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k m : ℕ} {A : Projection n k} (h : ∀ B : Projection n k,
    ¬Function.Injective (tensor B) → SymSq.Fixed.Limit A B) (hm : m < n)
    (D : Projection m k) : Compression.Cut A D := unpad h hm D

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, SingularPencil.Singular B → SymSq.Fixed.Limit A B) ↔ Thin L :=
  Compression.singular_iff ha

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} (hr : ¬SingularPencil.Singular A) :
    CyclicSystem A ↔ ∀ B : Projection n 2, SymSq.Fixed.Limit A B ↔
      ∃ c : ℂ, c • Minors.determinant A = Minors.determinant B := intrinsic_detector hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} {L : Blocks ℂ} (ha : SymSq.Fixed.Has A L) :
    (∀ B : Projection n 2, Minors.system B n = Minors.system A n →
      SymSq.Fixed.Limit A B) ↔ Thin L := fiber_top_iff ha

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {L : Segre.Blocks ℂ} {u : Vec n} :
    Roots L u ↔ (expanded L).Perm (List.ofFn u) := roots_iff

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n)
    {x y : Classes [1,n,2]} {L M : Segre.Blocks ℂ} {u v : Vec n}
    (hx : Represents L x) (ht : Thin L) (hy : Represents M y) (hu : Roots L u) (hv : Roots M v) :
    y ≤ x ↔ D.map v ≤ D.map u := comparison D hn hx ht hy hu hv

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) (v : Classes H) :
    ∃ a : RegularClasses n, a.val ∈ cyclicSet n ∧ detMap D hn a = v := section_exists D hn v

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
noncomputable example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) :
    GaloisInsertion (detMap D hn) (cyclic D hn) := insertion D hn

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {x y : Classes [1,n,2]} {L M : Segre.Blocks ℂ}
    (hx : Represents L x) (hy : Represents M y) (h : y ≤ x) :
    ∃ f, Allowed L f ∧ ∀ t j, profile L t j ≤ profile M (f t) j := profiles hx hy h

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example (n : ℕ) : IsUpperSet (cyclicSet n) := Determinants.upper n

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) {x : Classes [1,n,2]} {v : Classes H} :
    liftClass D hn v ⋖ x ↔ ∃ w, v ⋖ w ∧ x = liftClass D hn w := incoming D hn

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) (x : Classes [1,n,2]) :
    IsLeast (Set.Ici x ∩ cyclicSet n) (liftClass D hn (leastValue D hn x)) :=
  least_above D hn x

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) (v : Classes H) :
    {x | leastValue D hn x = v}.Finite ↔ v ≠ D.one ∨ n ≤ 4 := full_finite_iff D hn v

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) {j : ℕ} (hj : BinaryForms.Valid n j) (hs : 3 ≤ n-j) :
    Nonempty (Moduli.Sources (liftClass D hn (D.twoPoint j)) ≃ ℂ) := two_continuum D hn hj hs

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) {j : ℕ} (hj : 0 < j) (hl : j < n) :
    liftClass D hn (D.twoPoint j) = cyclicPair hj hl := lift_pair D hn hj hl

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} (D : BinaryForms.Diagram H n) (hn : 2 ≤ n) {J : Finset ℕ}
    (hv : BinaryForms.Common.Labels n J) (h : J.Nonempty) :
    shared n J = liftClass D hn '' BinaryForms.Common.sources D J := shared_eq D hn hv h

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example : Nonempty (↥(shared 8 {2,4}) ≃ ℂ) :=
  shared_large (by decide) (by simp [BinaryForms.Common.Labels,BinaryForms.Valid])
    (by decide) (by decide) (by decide)

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} (σ : ℂ ≃+* ℂ) (A : Projection n 2) (r s : ℂ) :
    detAt n (law (twistProjection σ A)) (σ r) (σ s) = σ (detAt n (law A) r s) :=
  twisted_det σ A r s

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} (σ : ℂ ≃+* ℂ) {x : Classes [1,n,2]} (h : x ∉ SingularPencil.locus n) :
    twistOrder σ _ x ∉ SingularPencil.locus n := twisted_regular σ h

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} {D : BinaryForms.Diagram H n}
    (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n) (σ : ℂ ≃+* ℂ) (v : Classes H) :
    twistOrder σ _ (liftClass D hn v) = liftClass D hn (twistOrder σ _ v) :=
  twisted_lift σ hD hn v

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} {D : BinaryForms.Diagram H n}
    (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n) (k : Subfield ℂ) (v : Classes H) :
    moduliField k (liftClass D hn v) = moduliField k v := lift_moduli hD hn k v

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {H : HF} {D : BinaryForms.Diagram H n}
    (hD : BinaryForms.Marked.Equivariant D) (hn : 2 ≤ n) (k : Subfield ℂ) (a : RegularClasses n) :
    classField k a.val = classField k (detMap D hn a) := regular_field hD hn k a

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {L : Segre.Blocks ℂ} {u v : Vec n} {x : Classes [1,n,2]}
    (hx : Represents L x) (hu : Roots L u) (hp : BinaryForms.SameProfile u v) :
    ∃ f : ℂ → ℂ, Set.InjOn f (rootsOf L) ∧ Roots (Collision.relabel L f) v :=
  move_profile hx hu hp

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n r : ℕ} (k : Subfield ℂ) {x : Classes [1,n,2]} {L : Segre.Blocks ℂ}
    (hx : Represents L x) :
    (∃ y ∈ typeSet n L, count k y = r) ↔ r ≤ (rootsOf L).card - 3 ∧ Available k r :=
  type_spectrum k hx

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {x y : Classes [1,n,2]} (k : Subfield ℂ)
    (hy : y ∉ SingularPencil.locus n) (h : y ≤ x) :
    count k y = count k x ∨ count k y = 0 := count_dichotomy k hy h

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {H : HF} {S : Set (Classes H)} {m : ℕ}
    (hc : Moduli.Constructible S)
    (hs : ∀ (k : Subfield ℂ) (r : ℕ), (∃ a ∈ S, count k a = r) ↔ r ≤ m ∧ Available k r) :
    affineDim (code '' S) = natDim m := dimension_of_available hc hs

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example : affineDim (code '' shared 8 {2,4}) = natDim 1 :=
  shared_dimension (by decide) (by simp [BinaryForms.Common.Labels,BinaryForms.Valid])
    (by decide) (by decide) (by decide)

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {H : HF} {I : Type} [Fintype I] {T : Set (I → ℂ)}
    {S : Set (Classes H)} (F : (I → ℂ) → Law (radicalDim H)) (hc : ConstructibleSet T)
    (hp : ∀ j, PolyOn id (fun t ↦ lawCoordinates (F t) j))
    (hi : ∀ t ∈ T, ∃ a ∈ S, F t ∈ orbit a)
    (ho : ∀ a ∈ S, ∃ t ∈ T, F t ∈ orbit a) : Moduli.Constructible S :=
  constructible_of_family F hc hp hi ho

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} (L : Segre.Blocks ℂ) (ι : ℂ → Fin n) :
    ConstructibleSet (labelDomain L ι) := label_constructible L ι

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {x : Classes [1,n,2]} {L : Segre.Blocks ℂ} (hx : Represents L x) :
    Moduli.Constructible (typeSet n L) := type_constructible hx

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {x : Classes [1,n,2]} {L : Segre.Blocks ℂ} (hx : Represents L x) :
    affineDim (code '' typeSet n L) = natDim ((rootsOf L).card - 3) := type_dimension hx

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {L : Segre.Blocks ℂ} {f : ℂ → ℂ} (hf : Set.InjOn f (rootsOf L)) :
    typeSet n (Collision.relabel L f) = typeSet n L := type_relabel hf

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {L M : Segre.Blocks ℂ} (h : (typeSet n L ∩ typeSet n M).Nonempty) :
    typeSet n L = typeSet n M := equal_of_inter h

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example (n : ℕ) : (Determinants.grid n).card = n := grid_card n

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example (n : ℕ) : (types n).ncard ≤ n * (n+1)^(n-1) := (finite_types n).2

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example (n : ℕ) : Moduli.Constructible (cyclicSet n) := cyclic_constructible n

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n s : ℕ} {P : Segre.Blocks ℂ → Prop} (h : StableLabels P) (hs : PeakSupport n P s) :
    affineDim (code '' realizeSet n P) = natDim (s-3) := family_dimension h hs

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (hl : s ≤ n) :
    ∃ L, (∃ x : Classes [1,n,2], Represents L x) ∧ Thin L ∧ (rootsOf L).card = s :=
  realize_support hn hs hl

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example : affineDim (code '' Determinants.stratum 9 6) = natDim 3 :=
  stratum_dimension (by decide) (by decide) (by decide)

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} (hn : 2 ≤ n) :
    affineDim (code '' {x : Classes [1,n,2] | IsMax x}) = natDim (n-3) :=
  maximal_dimension hn

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} {x : Classes [1,n,2]} {L : Segre.Blocks ℂ} (hx : Represents L x) (hs : (rootsOf L).card = n) :
    IsMax x := maximal_simple hx hs

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example : noncyclic 2 = ∅ := empty_two

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example : affineDim (code '' nonmaximal 7) = natDim 3 :=
  nonmaximal_dimension (by decide)

open Module Parameters SymSq Segre Segre.Collision Segre.Determinants in
example {n : ℕ} (hn : 2 ≤ n) :
    {x : Classes [1,n,2] | ¬ IsMax x}.Finite ↔ n ≤ 4 := full_nonmaximal_finite hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} (h : FreeRows B t)
    (hs : SingularPencil.Singular B) : k ≤ finrank ℂ (Dual ℂ (Vec n)) := h.bound hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Projection n 2} (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (ξ : Fin k → Vec n) (z : Vec n),
      FreeRows B (Compression.nodes k) ∧ RowRelation B (Compression.nodes k) k ξ z :=
  first_relation hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Projection n 2} {a : ℂ} {x : Vec n}
    (hx : member (tensor B) (atSlope a) x = 0) (b : ℂ) :
    member (tensor B) (atSlope b) x = (a-b) • member (tensor B) first x := row_at hx b

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ} {ξ : Fin k → Vec n} {z : Vec n}
    (h : RowRelation B t d ξ z) (ht : Function.Injective t) (hd : ∀ i, d ≠ t i)
    (hf : FreeRows B t) (j : Fin k) : ξ j ≠ 0 := h.support ht hd hf j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Projection n 2} (hs : SingularPencil.Singular B) :
    ∃ (k : ℕ) (ξ : Fin k → Vec n) (z : Vec n) (β : Vec n →ₗ[ℂ] Vec k),
      Frame B (Compression.nodes k) k ξ z β ∧ FreeRows B (Compression.nodes k) :=
  minimal_frame hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} (h : Frame B t d ξ z β) (s : ℂ)
    {g : Dual ℂ (Vec n)} (hg : ∀ x, β x = 0 → g x = 0) :
    ∃ a, member (tensor B) (atSlope s) (rowMap ξ z a) = g := h.range_row s hg

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    {s : ℂ} {u : Vec r} (hu : member (tensor (pull B ι LinearMap.id)) (atSlope s) u = 0) :
    ∃ y, β y = 0 ∧ π y = u ∧ member (tensor B) (atSlope s) y = 0 :=
  h.lift_kernel hp hu

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ} {ξ : Fin k → Vec n}
    (hf : FreeRows B t) (hd : ∀ i, d ≠ t i)
    (he : ∀ i, member (tensor B) (atSlope (t i)) (ξ i) = 0)
    (hs : member (tensor B) (atSlope d) (∑ i, ξ i) = 0) (j : Fin k) :
    ξ j = 0 := hf.spare_sum hd he hs j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (hf : FreeRows B t) (u : Fin k → Vec r)
    (hu : ∀ i, member (tensor (pull B ι LinearMap.id)) (atSlope (t i)) (u i) = 0)
    (hs : ∑ i, u i = 0) (j : Fin k) : u j = 0 := h.residual_independent hf hp u hu hs j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k n : ℕ} {U : Fin k → Submodule ℂ (Vec n)}
    (hi : ∀ x : Fin k → Vec n, (∀ i, x i ∈ U i) → ∑ i, x i = 0 → ∀ i, x i = 0)
    (f : Fin k → Dual ℂ (Vec n)) :
    ∃ g : Dual ℂ (Vec n), ∀ i x, x ∈ U i → g x = f i x :=
  simultaneous_extension (U := U) hi f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {D : Vec n →ₗ[ℂ] Dual ℂ (Vec n)}
    (hs : ∀ u v, D u v = D v u) (f : Dual ℂ (Vec n)) :
    (∃ x, D x = f) ↔ ∀ u, D u = 0 → f u = 0 := row_iff hs f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {D : Fin k → Vec n →ₗ[ℂ] Dual ℂ (Vec n)}
    (hs : ∀ i u v, D i u v = D i v u)
    (hi : ∀ x : Fin k → Vec n, (∀ i, D i (x i) = 0) → ∑ i, x i = 0 → ∀ i, x i = 0)
    {a : Vec k} (ha : ∀ i, a i ≠ 0) (f : Fin k → Dual ℂ (Vec n)) :
    ∃ (g : Dual ℂ (Vec n)) (v : Fin k → Vec n), ∀ i, f i = D i (v i) + a i • g :=
  correct_rows hs hi ha f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (hf : FreeRows B t) {Y : Fin k → Vec n} (hY : ∀ i, β (Y i) = basisVector i) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r) (g : Dual ℂ (Vec r)), (∀ x, β x = 0 → w x = π x) ∧
      ∀ i u, atSlope (t i) (tensor B (Y i) (ι u)) =
        atSlope (t i) (tensor (pull B ι LinearMap.id) (w (Y i)) u) + (t i-d) * g u :=
  h.correct hf hp hY

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    {w : Vec n →ₗ[ℂ] Vec r} (hw : ∀ x, β x = 0 → w x = π x)
    (x y) (hx : β x = 0) (hy : β y = 0) :
    tensor (B - pull (pull B ι LinearMap.id) w LinearMap.id) x y = 0 :=
  h.residual_zero hp hw x y hx hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (hf : FreeRows B t) :
    ∃ (w : Vec n →ₗ[ℂ] Vec r), ∃ α γ,
      CrossBlock (B - pull (pull B ι LinearMap.id) w LinearMap.id) t d α β γ ∧
      (∀ x, β x = 0 → w x = π x) ∧ ∀ x, β x = 0 → π x = 0 → γ x = (P x).2 :=
  h.exact_cross hf hp

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    {x : Vec n} (hx : β x = 0) (hq : π x = 0) (hc : (P x).2 = 0)
    (he : ∀ y, tensor B x y = 0) : x = 0 := h.separate hp hx hq hc he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k : ℕ) : finrank ℂ (ChainSpace k) = 2*k+1 := chain_dim k

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k : ℕ} {B : Projection n 2} {t : Vec k} {d : ℂ}
    {ξ : Fin k → Vec n} {z : Vec n} {β : Vec n →ₗ[ℂ] Vec k} {r : ℕ}
    {P : Vec n →ₗ[ℂ] Vec k × ℂ} {ι : Vec r →ₗ[ℂ] Vec n} {π : Vec n →ₗ[ℂ] Vec r}
    (h : Frame B t d ξ z β) (hp : Compression.Complement (rowMap ξ z) β P ι π)
    (hf : FreeRows B t) : SplitsOff B t d (pull B ι LinearMap.id) := h.split_off hf hp

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Projection n 2} (hs : SingularPencil.Singular B) :
    ∃ (k r : ℕ) (H : Projection r 2),
      n = r + 2*k + 1 ∧ FreeRows B (Compression.nodes k) ∧ SplitBlock B k H :=
  split_singular hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (B : Projection n 2) :
    ∃ (L : List ℕ) (r : ℕ) (R : Projection r 2), Compression.Decomposition B L R :=
  decomposition B

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} (x y : ChainSpace k) :
    Kronecker.block k x y = chainValue (Compression.nodes k) k x y := block_apply x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k r : ℕ} {A : Projection n 2} {H : Projection r 2} :
    SplitBlock A k H ↔ Congruent (tensor A) (Kronecker.orth (Kronecker.block k) (tensor H)) :=
  split_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k : ℕ) {l : Dual ℂ (Vec 2)} (hl : l ≠ 0) :
    Function.Surjective (Kronecker.leg k l) := leg_onto k hl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} {l : Dual ℂ (Vec 2)} (hl : l ≠ 0) (x : ChainSpace k) :
    member (Kronecker.block k) l x = 0 ↔ x.2 = 0 ∧ Kronecker.leg k l x.1 = 0 :=
  block_kernel hl x

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k : ℕ) {l : Dual ℂ (Vec 2)} (hl : l ≠ 0) :
    Kronecker.nullity (Kronecker.block k) l = 1 := block_nullity k hl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2}
    (h : Congruent (tensor A) (tensor B)) (l : Dual ℂ (Vec 2)) :
    Kronecker.nullity (tensor A) l = Kronecker.nullity (tensor B) l := h.nullity_eq l

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) {l : Dual ℂ (Vec 2)} (hl : l ≠ 0) :
    Kronecker.nullity (tensor A) l = L.length + Kronecker.nullity (tensor H) l :=
  total_nullity h hl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) : L ≠ [] ↔ SingularPencil.Singular A :=
  list_nonempty_iff h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) (j : ℕ) :
    ConstantCorank (tensor A) j ↔ j = L.length ∧ r = 0 := constant_iff h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} :
    ConstantCorank (tensor A) 1 ↔
      ∃ k, n = 2*k+1 ∧ Congruent (tensor A) (Kronecker.block k) := corank_one_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} {F : PairMap (ChainSpace k)}
    (hs : ∀ x y, F x y = F y x) (hc : ConstantCorank F 1) :
    Congruent F (Kronecker.block k) := intrinsic_block hs (chain_dim k) hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (w : Vec 2 ≃ₗ[ℂ] Vec 2) (k : ℕ) :
    Congruent (Kronecker.outputs w (Kronecker.block k)) (Kronecker.block k) :=
  output_block w k

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) (w : Vec 2 ≃ₗ[ℂ] Vec 2) :
    Compression.Decomposition (Kronecker.change w A) L (Kronecker.change w H) :=
  change_decomposition w h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {H : Projection r 2} {L : List ℕ}
    (hr : ¬ SingularPencil.Singular H) (hd : n = r + blockSize L) :
    ∃ A : Projection n 2, Compression.Decomposition A L H := realize_list hr hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) {M : List ℕ} (hp : L.Perm M) :
    Compression.Decomposition A M H := Kronecker.permute h hp

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m r s : ℕ} {A : Projection n 2} {B : Projection m 2}
    {H : Projection r 2} {R : Projection s 2} {L M : List ℕ}
    (h : Compression.Decomposition A L H) (h' : Compression.Decomposition B M R)
    (hp : L.Perm M) (he : Kronecker.Equivalent (tensor H) (tensor R)) :
    Kronecker.Equivalent (tensor A) (tensor B) := lift_equivalence h h' hp he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} : Function.Surjective A ↔
    ∀ l : Dual ℂ (Vec 2), l ≠ 0 → Kronecker.nullity (tensor A) l < n :=
  Kronecker.surjective_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) :
    Function.Surjective A ↔ (∃ k ∈ L, 0 < k) ∨ Function.Surjective H := list_onto h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {H : Projection r 2} {L : List ℕ} :
    (∃ x : Classes [1,n,2], Kronecker.Presents L H x) ↔
      n = r + blockSize L ∧ ¬ SingularPencil.Singular H ∧
      ((∃ k ∈ L, 0 < k) ∨ Function.Surjective H) := Kronecker.presents_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {x y : Classes [1,n,2]} {H : Projection r 2}
    {R : Projection s 2} {L M : List ℕ}
    (h : Kronecker.Presents L H x) (h' : Kronecker.Presents M R y) (hp : L.Perm M)
    (he : Kronecker.Equivalent (tensor H) (tensor R)) : x = y := h.eq h' hp he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} :
    (∀ j, FreeRows A (Compression.nodes j)) ↔ ¬ SingularPencil.Singular A := Kronecker.free_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} :
    Kronecker.defect (tensor A) (n+1) = 0 ↔ ¬ SingularPencil.Singular A := last_defect

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} (h : Congruent (tensor A) (tensor B)) (j : ℕ) :
    Kronecker.defect (tensor A) j = Kronecker.defect (tensor B) j := h.defect_eq j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n k r : ℕ} {A : Projection n 2} {H : Projection r 2} (h : SplitBlock A k H) (j : ℕ) :
    Kronecker.defect (tensor A) j =
      Kronecker.defect (Kronecker.block k) j + Kronecker.defect (tensor H) j := split_defect h j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k j : ℕ) : finrank ℂ (Kronecker.Choices k j) = j := choices_dim k j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k j : ℕ) : Kronecker.defect (Kronecker.block k) j =
    finrank ℂ (LinearMap.ker (Kronecker.balance k j)) := block_defect_eq k j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} (i : Fin k) :
    Kronecker.leg k first (basisVector i,0) = basisVector i := leg_basis i

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k j : ℕ) : Kronecker.defect (Kronecker.block k) j = j-k := block_defect k j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) (k : ℕ) :
    L.count k = Kronecker.defect (tensor A) (k+1) + Kronecker.defect (tensor A) (k-1) -
      2 * Kronecker.defect (tensor A) k := Kronecker.multiplicity h k

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {A Z : Projection n 2} {H : Projection r 2} {R : Projection s 2}
    {L M : List ℕ} (h : Compression.Decomposition A L H) (g : Compression.Decomposition Z M R) :
    (∀ j, 1 ≤ j → j ≤ (n+1)/2 → Kronecker.defect (tensor A) j =
      Kronecker.defect (tensor Z) j) ↔ L.Perm M := tests_iff h g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (k : ℕ) : Kronecker.basic k ∈ Kronecker.relations (Kronecker.block k) (k+1) :=
  basic_relation k

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} (h : ¬ SingularPencil.Singular A) (p : ℕ) :
    rowPerp (tensor A) p = ⊤ := regular_perp h p

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} (p : ℕ) :
    rowPerp (Kronecker.orth (tensor A) (tensor B)) p =
      (rowPerp (tensor A) p).prod (rowPerp (tensor B) p) :=
  sum_perp_eq _ _ _

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {p k : ℕ} (hp : k+1 ≤ p) (u : ChainSpace k) :
    u ∈ rowPerp (Kronecker.block k) p ↔ u.2 = 0 := block_perp hp u

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} {r p : ℕ} {H : Projection r 2}
    (h : Recovers (tensor B) (tensor H) p) (he : Congruent (tensor A) (tensor B)) :
    Recovers (tensor A) (tensor H) p := h.transport he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A : Projection n 2} {H : Projection r 2} {L : List ℕ}
    (h : Compression.Decomposition A L H) :
    Recovers (tensor A) (tensor H) ((n+1)/2) := recover_half h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2} {r p : ℕ} {H : Projection r 2}
    (h : Recovers (tensor A) (tensor H) p) (g : Recovers (tensor A) (tensor B) p)
    (hi : Function.Injective (tensor H)) (hj : Function.Injective (tensor B)) :
    Congruent (tensor H) (tensor B) := h.unique g hi hj

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m r s : ℕ} {A : Projection n 2} {B : Projection m 2}
    {H : Projection r 2} {R : Projection s 2} {L M : List ℕ}
    (h : Compression.Decomposition A L H) (h' : Compression.Decomposition B M R)
    (he : Congruent (tensor A) (tensor B)) :
    Congruent (tensor H) (tensor R) := residual_eq h h' he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m r s : ℕ} {A : Projection n 2} {B : Projection m 2}
    {H : Projection r 2} {R : Projection s 2} {L M : List ℕ}
    (h : Compression.Decomposition A L H) (h' : Compression.Decomposition B M R) :
    Kronecker.Equivalent (tensor A) (tensor B) ↔
      L.Perm M ∧ Kronecker.Equivalent (tensor H) (tensor R) := Kronecker.equivalent_iff h h'

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {x y : Classes [1,n,2]} {H : Projection r 2}
    {R : Projection s 2} {L M : List ℕ}
    (h : Kronecker.Presents L H x) (g : Kronecker.Presents M R y) :
    x = y ↔ L.Perm M ∧ Kronecker.Equivalent (tensor H) (tensor R) := h.eq_iff g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (σ : ℂ ≃+* ℂ) (A : Projection n 2) :
    SingularPencil.Singular (twistProjection σ A) ↔ SingularPencil.Singular A :=
  Kronecker.twist_singular σ A

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {k : ℕ} (σ : ℂ ≃+* ℂ) (x y : ChainSpace k) :
    Parameters.twist σ _ (Kronecker.block k x y) =
      Kronecker.block k (twistBlock σ k x) (twistBlock σ k y) := twist_block σ x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) (σ : ℂ ≃+* ℂ) :
    Parameters.twistOrder σ _ x = x ↔
      Kronecker.Equivalent (tensor (twistProjection σ H)) (tensor H) := h.stabilizer σ

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {u : Classes [1,r,2]} {H : Projection r 2}
    {L : List ℕ} (h : Kronecker.Presents L H x) (hu : law H ∈ orbit u) (K : Subfield ℂ) :
    Parameters.moduliField K x = Parameters.moduliField K u := h.moduli K hu

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2}
    (h : Kronecker.Equivalent (tensor A) (tensor B)) :
    Function.Surjective A ↔ Function.Surjective B := ⟨h.independent,h.symm.independent⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} (h : ¬ SingularPencil.Singular A)
    (hs : ¬ Function.Surjective A) :
    ∃ (B : Projection n 2) (g : Regular (tensor B) first),
      Kronecker.Equivalent (tensor A) (tensor B) ∧ ∃ a : ℂ, op g = a • 1 :=
  scalar_chart h hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B : Projection n 2}
    (ha : ¬ SingularPencil.Singular A) (hb : ¬ SingularPencil.Singular B)
    (h : ¬ Function.Surjective A) (g : ¬ Function.Surjective B) :
    Kronecker.Equivalent (tensor A) (tensor B) := dependent_equivalent ha hb h g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) (hs : ¬ Function.Surjective H) (K : Subfield ℂ) :
    Parameters.moduliField K x = K ∧ Parameters.count K x = 0 :=
  ⟨h.moduli_of_dependent K hs,h.zero K hs⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) :
    (∃ u : Classes [1,r,2], Kronecker.Extends L u x) ↔ Function.Surjective H :=
  h.extends_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {u : Classes [1,r,2]} {L : List ℕ} (hd : n = r + blockSize L)
    (hu : u ∉ SingularPencil.locus r) :
    ∃! x : Classes [1,n,2], Kronecker.Extends L u x := extension_unique hd hu

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {S : Set (Classes [1,r,2])}
    (hd : n = r + blockSize L) (hs : S ⊆ (SingularPencil.locus r)ᶜ) :
    ∃ e : S ≃ extendSet n L S, ∀ u, Kronecker.Extends L u.val (e u).val :=
  extend_equiv hd hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) (K : Subfield ℂ) :
    Parameters.count K x ≤ n - blockSize L - 3 := h.block_bound K

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) (hr : 2 ≤ r)
    (K : Subfield ℂ) (j : ℕ) :
    (∃ x ∈ extendSet n L (Determinants.stratum r r), Parameters.count K x = j) ↔
      j ≤ r - 3 ∧ Parameters.Available K j := full_residual_spectrum K hd hr j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 3 ≤ n) :
    affineDim (Parameters.code '' SingularPencil.locus n) = natDim (n-4) :=
  singular_dimension hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) :
    affineDim (Parameters.code '' {x : Classes [1,n,2] | ¬ IsMax x}) = natDim (n-4) :=
  full_nonmaximal_dimension hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (L : List ℕ) : 3 * L.length ≤ blockSize L + 2 * L.count 0 :=
  (cost_lower L).1

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} (K : Subfield ℂ) (hx : x ∈ SingularPencil.locus n)
    (hp : 0 < Parameters.count K x) (he : n - 4 ≤ Parameters.count K x) :
    x ∈ extendSet n [0] (Determinants.stratum (n-1) (n-1)) :=
  singular_extremal K hx hp he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) :
    affineDim (Set.range (Parameters.code (H := [1,n,2]))) = natDim (n-3) :=
  all_dimension hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) :
    affineDim (Parameters.code '' (Determinants.stratum n n)ᶜ) = natDim (n-4) :=
  nonsimple_dimension hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} (K : Subfield ℂ) (hm : ¬ IsMax x)
    (hp : 0 < Parameters.count K x) (he : n - 4 ≤ Parameters.count K x) :
    x ∈ Determinants.stratum n (n-1) ∪ extendSet n [0] (Determinants.stratum (n-1) (n-1)) :=
  nonmaximal_extremal K hm hp he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {F : PairMap (Vec s)} (e : Vec n ≃ₗ[ℂ] Vec s × Vec r)
    (hf : ∀ a b, F a b = F b a) (H : Projection r 2) :
    joinLaw e hf (law H) = law (joinPair e hf H) := join_eq e hf H

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) :
    ∃ f : Law (r+2) → Law (n+2), (∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i)) ∧
      ∀ H : Projection r 2, ¬ SingularPencil.Singular H →
        ∃ A : Projection n 2, Compression.Decomposition A L H ∧ f (law H) = law A :=
  list_family hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {H : HF} {d : Law (radicalDim H)} {x : Classes H} (h : d ∈ orbit x) :
    Parameters.tableCode _ (lawCoordinates d) = Parameters.code x := orbit_code h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {r : ℕ} {S : Set (Classes [1,r,2])} (hs : Moduli.Constructible S) :
    ConstructibleSet (tableDomain S) := table_domain hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) :
    Moduli.ConstructibleRel (Kronecker.Extends (r := r) (n := n) L) := extension_graph hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {S : Set (Classes [1,r,2])} (hd : n = r + blockSize L)
    (hr : S ⊆ (SingularPencil.locus r)ᶜ) (hs : Moduli.Constructible S) :
    affineDim (Parameters.code '' extendSet n L S) = affineDim (Parameters.code '' S) :=
  extend_dimension hd hr hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {P : Segre.Blocks ℂ} {u : Classes [1,r,2]}
    (hd : n = r + blockSize L) (hu : Segre.Represents P u) :
    affineDim (Parameters.code '' extendSet n L (Determinants.typeSet r P)) =
      natDim ((rootsOf P).card - 3) := extended_type_dimension hd hu

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) :
    (dependentSet n L r).ncard = if ∃ k ∈ L, 0 < k then 1 else 0 := dependent_count hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) :
    Moduli.Constructible (indexSet n L r) := index_constructible hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (h : (indexSet n L r).Nonempty) :
    affineDim (Parameters.code '' indexSet n L r) = natDim (r-3) := index_dimension h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} (hd : n = r + blockSize L) (hr : r ≤ 3) :
    (indexSet n L r).ncard = ((SingularPencil.locus r)ᶜ).ncard +
      if ∃ k ∈ L, 0 < k then 1 else 0 := index_card hd hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : SingularPencil.locus 3 = indexSet 3 [0] 2 ∪ indexSet 3 [1] 0 := small_singular

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {r : ℕ} (hr : r ≤ 3) :
    ((SingularPencil.locus r)ᶜ).ncard = regularNumber r := regular_small hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} (A : Projection n q) : compressLinear n q (law A) = A := compress_law A

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q m p b : ℕ} {A : Projection n q} {B : Projection m p}
    (h : rankAtMost A b) (hr : Restricts A B) : rankAtMost B b := h.restricts hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {x y : Classes [1,n,q]} (h : y ≤ x) :
    normalRank y ≤ normalRank x := normal_mono h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) : normalRank x + L.length = n := h.normal

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) : activeDim x + L.count 0 = n := h.active

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x : Classes [1,n,2]} {H : Projection r 2} {L : List ℕ}
    (h : Kronecker.Presents L H x) :
    2 * activeDim x + r = 3 * normalRank x ↔ ∀ k ∈ L, k ≤ 1 := h.tight

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m b : ℕ} (hn : 0 < n) (hm : n ≤ m) (hb : 3*b/2 ≤ n) (x y : rankIdeal n b) :
    Arrow (rankIso hn hm hb x).val (rankIso hn hm hb y).val ↔ Arrow x.val y.val :=
  rankIso_arrow hn hm hb x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (rankIdeal n 3) = 9 ∧ coverCount (rankIdeal n 3) = 10 := nine_counts hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m k : ℕ} {D : Vec n →ₗ[ℂ] Module.Dual ℂ (Vec m)}
    (h : k ≤ finrank ℂ (LinearMap.range D)) :
    ∃ (X : Fin k → Vec n) (Y : Fin k → Vec m), Matrix.of (fun i j ↦ D (X i) (Y j)) = 1 :=
  identity_minor h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {A : Projection n q} {x : Classes [1,n,q]} (ha : law A ∈ orbit x) (b : ℕ) :
    normalRank x ≤ b ↔ width A (b+1) = 0 := rank_by_minors ha

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 4 ≤ n) (i : SingularPencil.FourVariables.nine.Vertex) :
    normalRank (nineDiagram hn i).val = if 6 ≤ i.idx.val then 2 else 3 := rank_label hn i

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : Set.range threeEmbedding = rankIdeal 3 2 := three_range

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (rankIdeal n 2) = 3 ∧ coverCount (rankIdeal n 2) = 2 := three_counts hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} {A : Projection n q} {x : Classes [1,n,q]} (ha : law A ∈ orbit x) (S : Set (Classes [1,n,q])) :
    x ∈ closure S ↔ law A ∈ lawClosure (coordinateLaws S) := coordinate_closure S ha

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n q b : ℕ) :
    IsClosed {x : Classes [1,n,q] | normalRank x ≤ b} := normal_closed n q b

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q m p : ℕ} {S : Set (Classes [1,n,q])} {T : Set (Classes [1,m,p])}
    (hs : ∀ y ∈ S, ∀ P : Projection n q, law P ∈ orbit y →
      ∃ t ∈ T, ∃ Q : Projection m p, law Q ∈ orbit t ∧ Restricts Q P)
    {x : Classes [1,n,q]} {z : Classes [1,m,p]} {A : Projection n q} {B : Projection m p}
    (hx : x ∈ closure S) (ha : law A ∈ orbit x) (hb : law B ∈ orbit z)
    (h : Restricts A B) : z ∈ closure T := rectangular_limit hs hx ha hb h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m q : ℕ} (hn : 0 < n) (hq : 0 < q) (hm : n ≤ m) :
    Topology.IsClosedEmbedding (adjoin hn hq hm) := adjoin_embedding hn hq hm

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n q b m : ℕ) :
    IsLocallyClosed {x : Classes [1,n,q] | normalRank x = b ∧ activeDim x = m} :=
  rank_locallyClosed n q b m

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b m : ℕ} (h : Kronecker.Fits n b m) :
    indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) ⊆ rankStratum n b m := h.short

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b m : ℕ} (h : Kronecker.Fits n b m) :
    affineDim (Parameters.code '' rankStratum n b m) = natDim (3*b-2*m-3) :=
  rank_stratum_dimension h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b m : ℕ} (h : Kronecker.Fits n b m) :
    (rankStratum n b m).Finite ↔ 3*b-2*m ≤ 3 := rank_stratum_finite h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m b : ℕ} (hn : 0 < n) (hm : n < m) (hb : 2 ≤ b) :
    Set.range (rankEmbedding hn hm.le b) = rankIdeal m b ↔ 3*b/2 ≤ n :=
  rank_range_iff hn hm hb

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {L : List ℕ} (h : L.sum + L.count 0 ≤ L.length + 1) :
    ∃ z a, L.Perm (shortIndices z a) ∨ L.Perm (2 :: shortIndices z a) := near_minimal h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b m : ℕ} {x : Classes [1,n,2]} (hx : x ∈ rankStratum n b m) (ht : 3*b-2*m ≤ 3) :
    x ∈ indexSet n (shortIndices (n-m) (m-b)) (3*b-2*m) ∨
      b < m ∧ 2 ≤ 3*b-2*m ∧
      x ∈ indexSet n (2 :: shortIndices (n-m) (m-b-1)) (3*b-2*m-2) := finite_lists hx ht

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : (rankStratum 8 5 6).ncard = 7 :=
  rank_card (by unfold Kronecker.Fits; decide) (by decide)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b m : ℕ} {x : Classes [1,n,2]} (K : Subfield ℂ) (hx : x ∈ rankStratum n b m)
    (hp : 0 < Parameters.count K x) (he : 3*b-2*m-3 ≤ Parameters.count K x) :
    x ∈ extendSet n (shortIndices (n-m) (m-b)) (Determinants.stratum (3*b-2*m) (3*b-2*m)) :=
  rank_stratum_max K hx hp he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) :
    affineDim (Parameters.code '' exactRank n b) = natDim (b-3) := exact_dimension hb hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n b : ℕ) : (rankIdeal n b).Finite ↔ min n b ≤ 3 := ideal_finite

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b : ℕ} (hb : 2 ≤ b) (hn : b ≤ n) (hf : b ≤ 3) :
    (exactRank n b).ncard = regularNumber b + if b < n then 1 else 0 := exact_card hb hn hf

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} (d : Classes [1,n,q] → ℕ)
    (F : Projection n q →ₗ[ℂ] Vec n →ₗ[ℂ] Vec n)
    (he : ∀ (x : Classes [1,n,q]) (P : Projection n q), law P ∈ orbit x →
      d x = finrank ℂ (LinearMap.ker (F P))) (b : ℕ) :
    IsClosed {x | b ≤ d x} := closed_nullity d F he b

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (A : Projection n 2) (j : ℕ) :
    LinearMap.ker (rowMatrix n j A) = Kronecker.relations (tensor A) j := row_kernel A j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {x y : Classes [1,n,2]} {L M : List ℕ} {H : Projection r 2}
    {R : Projection s 2} (hx : Kronecker.Presents L H x) (hy : Kronecker.Presents M R y)
    (h : y ≤ x) (j : ℕ) : excess L j ≤ excess M j := excess_le hx hy h j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {D : HF} {S : Set (Classes D)} (h : IsLocallyClosed S)
    (x y : S) : Arrow x.val y.val ↔ Arrow x y := Moduli.locallyClosed_arrow h x y

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n : ℕ) (L : List ℕ) (r : ℕ) :
    IsLocallyClosed (indexSet n L r) := index_locallyClosed n L r

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {x y : Classes [1,n,2]} {L M : List ℕ} {H : Projection r 2}
    {R : Projection s 2} (hx : Kronecker.Presents L H x) (hy : Kronecker.Presents M R y)
    (h : y ≤ x) (hn : normalRank x = normalRank y) :
    M.sum ≤ L.sum ∧ s = r + 2 * (L.sum - M.sum) := residual_growth hx hy h hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n b r : ℕ) : IsLocallyClosed (residualStratum n b r) := residual_locallyClosed n b r

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (L : List ℕ) :
    ∃ M ∈ indexPartitions L.length L.sum, L.Perm (Kronecker.pad L.length M) := exists_pad L

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) {L : List ℕ} (hp : L ∈ indexPartitions (n-b) d) :
    (indexSet n (Kronecker.pad (n-b) L) r).Nonempty := h.realize hp

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) :
    residualStratum n b r = ⋃ L ∈ indexPartitions (n-b) d, indexSet n (Kronecker.pad (n-b) L) r :=
  h.union

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) (hr : r ≤ 3) (V : Finset (List ℕ))
    (hv : V ⊆ indexPartitions (n-b) d) :
    (⋃ L ∈ V, indexSet n (Kronecker.pad (n-b) L) r).ncard =
      V.card * (regularNumber r + if 0 < d then 1 else 0) := h.count_selected hr V hv

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) (hr : r ≤ 3) :
    (residualStratum n b r).ncard = (indexPartitions (n-b) d).card *
      (regularNumber r + if 0 < d then 1 else 0) := h.card hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) (hr : r ≤ 3) (m : ℕ) :
    (refined n b r m).ncard = (Kronecker.selected n b d m).card *
      (regularNumber r + if 0 < d then 1 else 0) := h.refined_card hr m

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {c d : ℕ} {L : List ℕ} (h : L ∈ fullLength c (d+c)) :
    ∃ M ∈ indexPartitions c d, addColumn c M = L := removeColumn h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c d : ℕ) :
    (indexPartitions (c+1) d).card = (indexPartitions c d).card +
      if c+1 ≤ d then (indexPartitions (c+1) (d-(c+1))).card else 0 := partition_step c d

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c d : ℕ) : lengthCount c d = (indexPartitions c d).card := lengthCount_spec c d

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b : ℕ} (hn : b ≤ n) (d m : ℕ) :
    selectedCount n b d m = (Kronecker.selected n b d m).card := selectedCount_spec hn d m

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (r w : ℕ) (hr : r ≤ 3) : rankReport r w = .finite w := by
  rw [rankReport,if_pos hr]

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n b : ℕ) (a : Option ℕ) :
    RankReport.Spec (rankFamily n b a) (rankQuery n b a) := rankQuery_spec n b a

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n b r d : ℕ} (h : Kronecker.Compatible n b r d) (m : ℕ) :
    (refined n b r m).Nonempty ↔ FitsLength n b d m := h.fitsLength

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n b r : ℕ) (a : Option ℕ) :
    RankReport.Spec (residualFamily n b r a) (residualQuery n b r a) :=
  residualQuery_spec n b r a

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (a : RankRequest) : RankReport.Spec a.family a.output := a.correct

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {S : Set (Classes [1,r,2])} (hs : S ⊆ (SingularPencil.locus r)ᶜ)
    (hu : u ∈ closure S) : x ∈ closure (extendSet n L S) := extension_limit h hs hu

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {r n : ℕ} (f : Vec r →ₗ[ℂ] Vec n) :
    ∃ g : Vec n →ₗ[ℂ] Vec (finrank ℂ (LinearMap.range f)), Function.Surjective (g.comp f) :=
  onto_range_coordinates f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (F : ℕ → Dual ℂ (Vec n)) :
    ∃ s : Finset ℕ, ∀ v, (∀ i ∈ s, F i v = 0) ↔ ∀ i, F i v = 0 := finite_tests F

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) : finrank ℂ (rowPerp (tensor A) n) + L.sum = n :=
  perp_dimension h (by omega)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) (j : ℕ) (v : Fin j → Vec n)
    (hv : v ∈ relations (tensor A) j) :
    ∃ Q : Law (n+2) → Fin j → Vec n, Q (law A) = v ∧
      ∀ l : Dual ℂ (Fin j → Vec n), PolyOn lawCoordinates (fun z ↦ l (Q z)) := by
  obtain ⟨Q,hQ,h0,_⟩ := move_relations_at h j
  exact ⟨fun z ↦ Q z v,h0 v hv,hQ v⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n q : ℕ} (A : Projection n q) : readTensor n q (law A) = tensor A := read_tensor A

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) (v : Vec n) (hv : v ∈ rowPerp (tensor A) n) :
    ∃ Q : Law (n+2) → Vec n, Q (law A) = v ∧
      ∀ l : Dual ℂ (Vec n), PolyOn lawCoordinates (fun z ↦ l (Q z)) := by
  obtain ⟨Q,hQ,h0,_⟩ := move_perp (p := n) h (by omega)
  exact ⟨fun z ↦ Q z v,h0 v hv,hQ v⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) (f : Vec r →ₗ[ℂ] Vec n)
    (hf : ∀ v, f v ∈ rowPerp (tensor A) n) :
    ∃ g : Law (n+2) → Vec r →ₗ[ℂ] Vec n, g (law A) = f ∧
      ∀ v i, PolyOn lawCoordinates (fun z ↦ g z v i) := by
  obtain ⟨g,hg,h0,_⟩ := move_section h (by omega) f hf
  exact ⟨g,h0,hg⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) :
    ∃ f : Law (n+2) → Law (r+2), f (law A) = law H ∧
      ∀ i, PolyOn lawCoordinates (fun z ↦ lawCoordinates (f z) i) := by
  obtain ⟨f,hf,h0,_⟩ := recover_family h
  exact ⟨f,h0,hf⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {A : Projection n 2} (ha : law A ∈ orbit x) :
    ∃ R : Projection r 2, Compression.Decomposition A L R ∧ law R ∈ orbit u := h.realize ha

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) (S : Set (Classes [1,r,2])) :
    x ∈ closure (extendSet n L S) ↔ u ∈ closure S := h.closure_iff

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {S : Set (Classes [1,r,2])} (hd : n = r + blockSize L)
    (hs : S ⊆ (SingularPencil.locus r)ᶜ) :
    ∃ e : S ≃ₜ extendSet n L S, ∀ u, Kronecker.Extends L u.val (e u).val :=
  extend_homeomorph hd hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {v : Classes [1,r,2]} {y : Classes [1,n,2]} (g : Kronecker.Extends L v y) :
    y ≤ x ↔ v ≤ u := h.le_iff g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A : Projection n 2} (h : ¬ SingularPencil.Singular A) :
    ∃ g : Module.End ℂ (Vec 2), ¬ SingularPencil.Singular (SymSq.pull A LinearMap.id g) ∧
      ¬ Function.Surjective (SymSq.pull A LinearMap.id g) := scalar_pull h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {y : Classes [1,n,2]} (hy : y ∈ dependentSet n L r) :
    y < x := dependent_lt h hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (n r : ℕ) (L : List ℕ) :
    IsLocallyClosed (extendSet n L (SingularPencil.locus r)ᶜ) := extend_locallyClosed n L r

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {v : Classes [1,r,2]} {y : Classes [1,n,2]} (g : Kronecker.Extends L v y) :
    Arrow x y ↔ Arrow u v := h.arrow_iff g

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {rows : List (Segre.Blocks ℂ)} (hr : Ranked rows) (f : ℂ → ℂ) :
    Segre.Admissible (Collision.joined rows f) ↔ Segre.Admissible rows.flatten :=
  merge_admissible hr f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {x : Classes [1,n,2]} (hx : x ∉ SingularPencil.locus n) :
    ∃! p : NonColumn n, oneNode p ≤ x ∧ ∀ t : NonColumn n, oneNode t ≤ x → oneNode t ≤ oneNode p :=
  greatest_one_root hx

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (hn : 2 ≤ n) : (SingularPencil.locus n)ᶜ = Set.Ici (leastRegular hn) :=
  regular_upper hn

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {u : Classes [1,r,2]} {x : Classes [1,n,2]}
    (h : Kronecker.Extends L u x) {y : Classes [1,n,2]} (hy : y ∈ dependentSet n L r) (hr : 2 ≤ r) :
    Arrow x y ↔ u = leastRegular hr := dependent_arrow h hy hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {r : ℕ} :
    Nonempty (WithBot (RegularClasses r) ≃o indexSet (r+3) [1] r) := by
  obtain ⟨e,_⟩ := index_order_positive (L := [1]) (r := r) (n := r+3) rfl (by simp)
  exact ⟨e⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
noncomputable example : regularFive.Vertex ≃o RegularClasses 3 := regularTernary

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : coverCount (RegularClasses 3) = 5 := regular_edges_small (r := 3) le_rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Type} [PartialOrder A] [Finite (WithBot A)] {x : A} (h : ∀ a, x ≤ a) :
    coverCount (WithBot A) = coverCount A + 1 := withBot_edges h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : Collision.inside (indexSet 6 [1] 3) = 6 := by
  rw [index_ambient_edges (by decide) (by decide)]
  decide

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : BalancedAt [1,2,1,2] 1 := balanced_iff.mpr (by decide)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {M : List ℕ} {s : ℕ} (hn : 7 = s + M.length + 2*M.sum)
    (hc : 2 ≤ M.length) (ha : Kronecker.excess M 1 = 0) (hb : Kronecker.excess M 2 ≤ 2) :
    [1,1].Perm M ∧ 1 = s :=
  BalancedAt.rigid (k := 1) (balanced_iff.mpr (by decide)) (by decide) hn hc (by rw [ha]; exact Nat.zero_le _) hb

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m j : ℕ} {A : Projection n 2} {a : Vec m →ₗ[ℂ] Vec n}
    {I : Submodule ℂ (Vec n)} (h : OrthogonalTo (tensor A) a I) (v : Fin j → Vec m) :
    v ∈ LinearMap.ker (h.equations j) ↔ onRow a j v ∈ Kronecker.relations (tensor A) j :=
  h.kernel v

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m j : ℕ} {A : Projection n 2} {a : Vec m →ₗ[ℂ] Vec n}
    {I : Submodule ℂ (Vec n)} (h : OrthogonalTo (tensor A) a I)
    (hi : finrank ℂ I + 2 = finrank ℂ (Vec n)) (ha : 3 ≤ finrank ℂ (Vec m)) :
    j - 2 ≤ finrank ℂ (LinearMap.ker (h.equations j)) := by
  simpa only [mul_one] using h.lower (c := 1) hi ha j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (j : ℕ) : Kronecker.excess [1,2,1] j = j*3 - 4 :=
  BalancedAt.excess_eq (k := 1) (balanced_iff.mpr (by decide)) j

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) :
    ∃ J : Submodule ℂ (Vec n), J ≤ recoveredSpace A ∧ L.length + L.sum ≤ finrank ℂ J ∧
      OrthogonalTo (tensor A) J.subtype (recoveredSpace A) :=
  recovered_radical h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A Z : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) {k : ℕ} (hl : BalancedAt L k)
    (hz : Compression.Decomposition Z L H) (he : SameRestriction A Z)
    (hb : ∀ j ≤ (n+1)/2, defect (tensor Z) j ≤ defect (tensor A) j) :
    recoveredSpace A = recoveredSpace Z := (stable_space h hl hz he hb).2

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A Z : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) {k : ℕ} (hl : BalancedAt L k)
    (he : SameRestriction A Z)
    (hb : ∀ j ≤ (n+1)/2, defect (tensor Z) j ≤ defect (tensor A) j) :
    Congruent (tensor Z) (tensor A) := balanced_congruence h hl he hb

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {d : ℕ} {f : ℂ → Law d} (hf : PolynomialCurve f)
    (g : Law d →ₗ[ℂ] Vec d →ₗ[ℂ] Vec d) :
    ∀ᶠ t in Filter.cofinite, finrank ℂ (LinearMap.ker (g (f t))) ≤
      finrank ℂ (LinearMap.ker (g (f 0))) := generic_nullity hf g 0

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} (A Z : Projection n 2) :
    ∀ᶠ t : ℂ in Filter.cofinite, ∀ j ≤ n, defect (tensor (A + t • Z)) j ≤ defect (tensor A) j := by
  simpa only [zero_smul,add_zero] using
    curve_defects (f := fun t ↦ A + t • Z) (Pencils.law_curve _ _) 0 n

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A Z : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) {k : ℕ} (hl : BalancedAt L k) (he : SameRestriction A Z) :
    SymSq.Fixed.Limit A Z := balanced_limit h hl he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A Z : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) {k : ℕ} (hl : BalancedAt L k)
    {a : recoveredSpace A →ₗ[ℂ] Vec n} (ha : Function.Injective a)
    (he : ∀ x y, tensor Z (a x) (a y) = tensor A x.val y.val) :
    SymSq.Fixed.Limit A Z := balanced_embedding h hl ha he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {A B Z : Projection n 2}
    (ha : ∀ Y : Projection n 2, ∀ e : Vec n ≃ₗ[ℂ] Vec n,
      (∀ x y, tensor Y x y = tensor B (e x) (e y)) → SymSq.Fixed.Limit A Y)
    (hd : SymSq.Fixed.Limit B Z) : SymSq.Fixed.Limit A Z := by
  apply lift_completion (B := B) (b := LinearMap.id) Function.injective_id ha
  rw [pull_id]
  exact hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {L : List ℕ} {A Z : Projection n 2} {H : Projection r 2}
    (h : Compression.Decomposition A L H) {k : ℕ} (hl : BalancedAt L k)
    {m : ℕ} (hm : m + L.sum = n) {b : Vec m →ₗ[ℂ] Vec n} (hb : Function.Injective b)
    (hc : Cut H (pull Z b LinearMap.id)) : SymSq.Fixed.Limit A Z :=
  balanced_cut h hl hm hb hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {H R : Projection r 2}
    (e : Vec n ≃ₗ[ℂ] ChainSpace 1 × Vec r) (h : SymSq.Fixed.Limit H R) :
    SymSq.Fixed.Limit (joinPair e block_symm H) (joinPair e block_symm R) :=
  join_limit e block_symm h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {A Z : Projection n 2} {H R : Projection r 2}
    (ha : SplitBlock A 2 H) (hz : SplitBlock Z 2 R) (h : SymSq.Fixed.Limit H R) :
    SymSq.Fixed.Limit A Z := split_limit ha hz h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {q : Vec n →ₗ[ℂ] Vec m} (hq : Function.Surjective q)
    (Y : Submodule ℂ (Vec m)) : n + finrank ℂ Y = finrank ℂ (Y.comap q) + m := by
  have h := comap_exact hq Y
  rwa [show finrank ℂ (Vec n) = n by simp [Vec],show finrank ℂ (Vec m) = m by simp [Vec]] at h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n m : ℕ} {A : Projection n 2} {B : Projection m 2}
    {L : List ℕ} (h : Compression.Decomposition A L B) :
    ∃ (p : ℕ) (a : Vec p →ₗ[ℂ] Vec n), p + L.sum + m = n + m ∧
      Function.Injective a ∧ Cut B (pull A a LinearMap.id) := by
  simpa only [pull_id] using lift_plane (b := LinearMap.id) h Function.injective_id

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x y : Classes [1,n,2]} {H : Projection r 2} {P : List ℕ}
    (hx : Kronecker.Presents (P ++ [2]) H x)
    {R : Projection (r+2) 2} (hy : Kronecker.Presents (P ++ [1]) R y)
    {b : Vec (r+1) →ₗ[ℂ] Vec (r+2)} (hb : Function.Injective b)
    (hc : Cut H (pull R b LinearMap.id)) : y ≤ x :=
  hx.transfer hy (k := 2) (by simp [BalancedAt]) (by simp) hb hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r : ℕ} {x y : Classes [1,n,2]} {H : Projection r 2} {P : List ℕ}
    (hx : Kronecker.Presents (2::3::P) H x) (hy : Kronecker.Presents (1::4::P) H y) : y ≤ x :=
  balance_pair hx hy

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (B : Vec 2 →ₗ[ℂ] Dual ℂ (Vec 2)) (hs : ∀ x y, B x y = B y x) :
    ∃ v, v ≠ 0 ∧ B v v = 0 := isotropic_line B hs (by simp [Vec])

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {D : End ℂ (Vec n)} (B : Vec n →ₗ[ℂ] Dual ℂ (Vec n))
    (hs : ∀ x y, B x y = B y x) (ha : ∀ x y, B (D x) y = B x (D y))
    (hd : 2 ≤ finrank ℂ (LinearMap.ker (D^2))) :
    ∃ x, x ≠ 0 ∧ D x = 0 ∧ B x x = 0 := ker_to_line B hs ha hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {s : ℕ} {R : Projection s 2} {N : Segre.Blocks ℂ}
    (h : Regular (tensor R) first) (hr : Records (op h) N) (hc : (rootsOf N).card < s) :
    ∃ (t : ℂ) (v : Vec s), v ≠ 0 ∧ first (tensor R v v) = 0 ∧
      ∀ y, second (tensor R v y) = t * first (tensor R v y) := isotropic_root h hr hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n : ℕ} {B : Vec n →ₗ[ℂ] Dual ℂ (Vec n)}
    (hs : ∀ x y, B x y = B y x) (hi : Function.Injective B)
    {v : Vec n} (hv : v ≠ 0) (h : B v v = 0) :
    ∃ g : Dual ℂ (LinearMap.ker (B v)), g ⟨v,h⟩ = 1 := by
  obtain ⟨g,hg,_⟩ := regular_slice hs hi hv h
  exact ⟨g,hg⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {s : ℕ} {R : Projection s 2} {Y : Submodule ℂ (Vec s)}
    {w : Y} {g : Dual ℂ Y} (hw : ∀ y : Y, tensor R w.val y.val = 0)
    (hg : g w = 1) (e : Vec 2 ≃ₗ[ℂ] Y) (d : Vec 1 ≃ₗ[ℂ] LinearMap.ker g) :
    Cut (pull R (Y.subtype.comp ((LinearMap.ker g).subtype.comp d.toLinearMap)) LinearMap.id)
      (pull R (Y.subtype.comp e.toLinearMap) LinearMap.id) :=
  radical_factor hw hg e d

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R : Projection 3 2} (h : Regular (tensor R) first) {t : ℂ}
    {v : Vec 3} (hv : v ≠ 0) (hi : first (tensor R v v) = 0)
    (he : ∀ z, second (tensor R v z) = t * first (tensor R v z)) :
    ∃ (H : Projection 1 2) (b : Vec 2 →ₗ[ℂ] Vec 3),
      Regular (tensor H) first ∧ Function.Injective b ∧ Cut H (pull R b LinearMap.id) :=
  eigenline_reduction rfl h hv hi he

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : (indexSet 6 [2] 1).Subsingleton := tiny_unique _ _ (by decide)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {y : Classes [1,5,2]} {R : Projection 2 2} {N : Segre.Blocks ℂ}
    (hy : Kronecker.Presents [1] R y)
    (h : Regular (tensor R) first) (hr : Records (op h) N) (hc : (rootsOf N).card < 2) :
    ∃ x ∈ indexSet 5 [2] 0, y < x := raise_index (P := []) (k := 1) hy rfl h hr hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {u : Classes [1,3,2]}
    (hx : x ∈ indexSet 6 [2] 1) (hy : Kronecker.Extends [1] u y)
    (hc : u ∉ Determinants.stratum 3 3) : y < x :=
  nonsimple_below (P := []) (k := 1) (r := 1) hx hy rfl (by decide) hc

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {I J : Submodule ℂ U} {B : U →ₗ[ℂ] Dual ℂ U}
    (ho : ∀ x ∈ I, ∀ y ∈ J, B x y = 0)
    (hi : Function.Injective (B.domRestrict I)) :
    finrank ℂ I + finrank ℂ J ≤ finrank ℂ U := orthogonal_dimension ho hi

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    {I J : Submodule ℂ U} {B : U →ₗ[ℂ] Dual ℂ U}
    (hs : ∀ x y, B x y = B y x)
    (ho : ∀ x ∈ I, ∀ y ∈ J, B x y = 0) (hj : J ≤ I)
    (hd : finrank ℂ U ≤ finrank ℂ I + finrank ℂ J) (hk : LinearMap.ker B ≠ ⊥) :
    ∃ v ∈ I, v ≠ 0 ∧ B v = 0 := radical_inside hs ho hj hd hk

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {s : ℕ} {R : Projection s 2} {N : Segre.Blocks ℂ} {I J : Submodule ℂ (Vec s)}
    (h : Regular (tensor R) first) (hr : Records (op h) N)
    (ho : ∀ x ∈ I, ∀ y ∈ J, tensor R x y = 0) (hj : J ≤ I)
    (hd : finrank ℂ (Vec s) ≤ finrank ℂ I + finrank ℂ J) :
    (rootsOf N).card ≤ finrank ℂ I := support_in_flag h hr ho hj hd

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 5 2} {H : Projection 0 2}
    (ha : Compression.Decomposition A [2] H) (f : Vec 4 →ₗ[ℂ] Vec 5) :
    ∃ I J : Submodule ℂ (Vec 4), J ≤ I ∧ 2 ≤ finrank ℂ J ∧
      4 ≤ finrank ℂ I + 2 ∧ ∀ x ∈ I, ∀ y ∈ J, tensor (pull A f LinearMap.id) x y = 0 :=
  rank_size_flag ha rfl f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 6 2} {H : Projection 1 2} {N : Segre.Blocks ℂ}
    (ha : Compression.Decomposition A [2] H) {f : Vec 5 →ₗ[ℂ] Vec 6}
    (h : Regular (tensor (pull A f LinearMap.id)) first) (hr : Records (op h) N) :
    (rootsOf N).card ≤ 3 := by
  have hb := compression_support ha rfl h hr
  change (rootsOf N).card + 2 ≤ 5 at hb
  omega

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {S : Set (Vec 4)} {v : Vec 4}
    (h : BinaryForms.Limit (BinaryForms.elementary '' S) (BinaryForms.elementary v))
    (hs : ∀ u ∈ S, BinaryForms.distinct u ≤ 3) : BinaryForms.distinct v ≤ 3 :=
  elementary_support h hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {m : ℕ} {S : Set (Law m)} {b : Law m} {T : Set (Vec 3)}
    (h : b ∈ lawClosure S) {F : Law m → Vec 3} {D : Law m → ℂ}
    (hf : ∀ i, PolyOn lawCoordinates fun z ↦ F z i) (hd : PolyOn lawCoordinates D)
    (hb : D b ≠ 0) (hs : ∀ z ∈ S, D z ≠ 0 → (fun i ↦ F z i / D z) ∈ T) :
    BinaryForms.Limit T (fun i ↦ F b i / D b) := law_ratio_limit h hf hd hb hs

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {R : Projection 4 2} {N : Segre.Blocks ℂ} (hb : law R ∈ lawClosure (supportLaws 4 2))
    (h : Regular (tensor R) first) (hr : Records (op h) N) :
    (rootsOf N).card ≤ 2 := support_limit (by decide) hb h hr

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : IsClosed (supportIdeal 6 5 3) := support_closed _ _ (by decide)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {H : Projection 1 2} (hx : Kronecker.Presents [2] H x)
    (hle : y ≤ x) : y ∈ supportIdeal 6 5 3 :=
  support_lower (by decide) (hx.support rfl) hle

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : Regular (trimmed 2) first := trim_first 2

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (c : ℂ) : ∃ a : (Vec 2 × Vec 2) →ₗ[ℂ] ChainSpace 2,
    ShowsRoots ((Kronecker.block 2).compl₁₂ a a) (translatedNodes 2 c) := translated_trim 2 c

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example (S : Finset ℂ) : ∃ c, Disjoint (translatedNodes 3 c) S ∧
    (translatedNodes 3 c).card = 3 := fresh_nodes _ S

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 6 2} {B : Projection 3 2} {S : Finset ℂ}
    (hk : SplitBlock A 1 B) {f : Vec 3 →ₗ[ℂ] Vec 3}
    (h : ShowsRoots (tensor (pull B f LinearMap.id)) S) :
    ∃ (g : Vec 5 →ₗ[ℂ] Vec 6) (T : Finset ℂ), S ⊆ T ∧ T.card = 1 + S.card ∧
      ShowsRoots (tensor (pull A g LinearMap.id)) T := extend_compression hk h rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 6 2} {H : Projection 3 2} {N : Segre.Blocks ℂ}
    (ha : Compression.Decomposition A [1] H) (hh : SymSq.Fixed.Has H N) :
    ∃ (g : Vec 5 →ₗ[ℂ] Vec 6) (D : Segre.Blocks ℂ),
      SymSq.Fixed.Has (pull A g LinearMap.id) D ∧ 1 + (rootsOf N).card ≤ (rootsOf D).card :=
  witness_compression ha hh rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {n r s : ℕ} {H : Projection r 2} {L M : List ℕ}
    {x y : Classes [1,n,2]} {u : Classes [1,s,2]} (hx : Kronecker.Presents L H x)
    (hy : Kronecker.Extends M u y) (hs : u ∈ Determinants.stratum s s)
    (hn : normalRank x = normalRank y) (hle : y ≤ x) :
    r = s ∧ L.sum = M.sum := no_growth_simple hx hy hs hn hle

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,6,2]} {u : Classes [1,3,2]}
    (hx : x ∈ indexSet 6 [2] 1) (hy : Kronecker.Extends [1] u y) :
    y < x ↔ u ∉ Determinants.stratum 3 3 :=
  tiny_raise_iff (P := []) (k := 1) (r := 1) hx hy rfl (by decide)

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {B : Projection 7 2} {H : Projection 3 2} {I : Submodule ℂ (Vec 7)}
    {q : I →ₗ[ℂ] Vec 3} (he : FactorsOn B H q)
    {l : Dual ℂ (Vec 2)} (h : Regular (tensor B) l) :
    finrank ℂ (LinearMap.ker ((member (tensor H) l).comp q)) + finrank ℂ I ≤ 7 :=
  he.kernel h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {B : Projection 7 2} {H : Projection 3 2} {I : Submodule ℂ (Vec 7)}
    {q : I →ₗ[ℂ] Vec 3} (he : FactorsOn B H q)
    (h : Regular (tensor B) first) (hi : 7 ≤ finrank ℂ I + 2) :
    Function.Surjective q ∧ finrank ℂ (LinearMap.ker q) = 2 :=
  ⟨(he.full h (d := 2) rfl hi).2.1,(he.full h (d := 2) rfl hi).2.2.1⟩

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {B : Projection 7 2} {H : Projection 3 2} {I : Submodule ℂ (Vec 7)}
    {q : I →ₗ[ℂ] Vec 3} (he : FactorsOn B H q)
    (h : Regular (tensor B) first) {N : Segre.Blocks ℂ} (hr : Records (op h) N)
    (hi : 7 ≤ finrank ℂ I + 2) {t : ℂ} (ht : t ∈ rootsOf N)
    (hh : Regular (tensor H) (atSlope t)) :
    ∃ v : (LinearMap.ker q).map I.subtype, (op h).HasEigenvector t v.val :=
  he.away h hr rfl hi ht hh

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {B : Projection 7 2} {H : Projection 3 2} {I : Submodule ℂ (Vec 7)}
    {q : I →ₗ[ℂ] Vec 3} (he : FactorsOn B H q)
    {N : Segre.Blocks ℂ} (h : SymSq.Fixed.Has B N) {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D)
    (hi : 7 ≤ finrank ℂ I + 2) : rootsOf D ⊆ rootsOf N := (he.support h hs (d := 2) rfl hi).1

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 9 2} {H : Projection 3 2} (ha : Compression.Decomposition A [0,2] H)
    (f : Vec 6 →ₗ[ℂ] Vec 9) : ∃ (I : Submodule ℂ (Vec 6)) (q : I →ₗ[ℂ] Vec 3),
    6 ≤ finrank ℂ I + 2 ∧ FactorsOn (pull A f LinearMap.id) H q := pullback_factor ha f

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {H R : Projection 3 2} (he : Kronecker.Equivalent (tensor H) (tensor R))
    {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D) {N : Segre.Blocks ℂ} (h : SymSq.Fixed.Has R N) :
    (rootsOf D).card = (rootsOf N).card := he.root_count hs h

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x : Classes [1,9,2]} {H : Projection 3 2} (hx : Kronecker.Presents [0,2] H x)
    {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D) (hd : (rootsOf D).card = 1) :
    x ∈ supportIdeal 9 7 3 := by
  simpa only [hd] using hx.sharp_support hs (m := 7) rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {A : Projection 9 2} {H : Projection 3 2} (ha : Compression.Decomposition A [0,2] H)
    {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D) :
    ∃ (g : Vec 7 →ₗ[ℂ] Vec 9) (N : Segre.Blocks ℂ), SymSq.Fixed.Has (pull A g LinearMap.id) N ∧
    rootsOf D ⊆ rootsOf N ∧ (rootsOf N \ rootsOf D).card = 2 :=
  exact_compression_support ha hs rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x : Classes [1,9,2]} {H : Projection 3 2} (hx : Kronecker.Presents [0,2] H x) :
    ∃ (R : Projection 3 2) (D : Segre.Blocks ℂ), Kronecker.Presents [0,2] R x ∧
      SymSq.Fixed.Has R D := hx.in_chart

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x : Classes [1,9,2]} {H : Projection 3 2} (hx : Kronecker.Presents [0,2] H x)
    {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D) (hd : (rootsOf D).card = 1) : maxRoots x = 3 := by
  rw [hx.max_roots hs,hd]
  rfl

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example : IsClosed (rootIdeal 9 7 3) := root_closed _ _ _

open Polynomial Module SymSq SymSq.Minors Segre Segre.Compression Segre.Kronecker Segre.Collision Segre.Deformation RegularPencil Congruence in
example {x y : Classes [1,9,2]} {H : Projection 3 2} {R : Projection 5 2}
    (hx : Kronecker.Presents [0,2] H x) (hy : Kronecker.Presents [0,1] R y)
    {D : Segre.Blocks ℂ} (hs : SymSq.Fixed.Has H D) (hd : (rootsOf D).card = 1)
    {N : Segre.Blocks ℂ} (ht : SymSq.Fixed.Has R N) (h : y ≤ x) :
    (rootsOf N).card ≤ 2 := by
  have hn : normalRank x = normalRank y := hx.rank_eq.trans hy.rank_eq.symm
  simpa only [hd] using (root_loss hx hy hs ht h hn).2.2.1

section RankDiagrams

open HilbertModality FiniteHilbert FiniteHilbert.Calculator
open FiniteHilbert.Segre FiniteHilbert.Segre.Kronecker FiniteHilbert.Segre.Compression

example {v : RegularClasses 3} (ht : IsTop v) (u : RegularClasses 3) :
    u.val ∈ Determinants.stratum 3 3 ↔ u = v := simple_iff_top ht

example {x y : Classes [1,8,2]} (hx : x ∈ indexSet 8 [0,0,2] 1)
    (hy : y ∈ dependentSet 8 [0,0,1] 3) : y < x :=
  dependent_below_raised (P := [0,0]) (k := 1) (s := 3) (r := 1) hx hy rfl le_rfl

example {x : Classes [1,8,2]}
    (h : RankLabel.Marks [0,0] 1 1 regularTernary .raised x) :
    x ∈ indexSet 8 [0,0,2] 1 := h

example {x y : Classes [1,8,2]}
    (hx : RankLabel.Marks [0,0] 1 1 regularTernary .raised x)
    (hy : RankLabel.Marks [0,0] 1 1 regularTernary (.regular (regularFive.enum 0)) y) :
    ¬ y ≤ x := fun h ↦ ((hy.le_iff hx regular_five_top rfl le_rfl).mp h) rfl

example {x y : Classes [1,8,2]}
    (hx : RankLabel.Marks [0,0] 1 1 regularTernary .raised x)
    (hy : RankLabel.Marks [0,0] 1 1 regularTernary .raised y) :
    x = y := hx.unique hy le_rfl

example : rankStratum 8 5 6 = indexSet 8 [0,0,1] 3 ∪ indexSet 8 [0,0,2] 1 :=
  ((by decide : Fits 8 5 6).pair_lists (by decide) (s := 3) rfl (r := 1) rfl le_rfl).2

example : ∃ e : rankFour.Vertex ≃o rankStratum 5 4 5,
    ∀ i, RankLabel.Marks [] 1 0 regularBinary (fourLabel i) (e (rankFour.enum i)).val :=
  (by decide : Fits 5 4 5).four_diagram (by decide) rfl

example : ∃ e : rankSeven.Vertex ≃o rankStratum 8 5 6,
    ∀ i, RankLabel.Marks [0,0] 1 1 regularTernary (sevenLabel i) (e (rankSeven.enum i)).val :=
  (by decide : Fits 8 5 6).seven_diagram (by decide) rfl

example : Nonempty (RegularClasses 20 ≃o rankStratum 37 20 20) :=
  ⟨equalRankOrder (by decide)⟩

example : ∃ x, rankStratum 3 2 3 = {x} :=
  (by decide : Fits 3 2 3).unique_class (by decide)

example : Collision.inside (rankStratum 8 5 6) = 7 :=
  rank_ambient_edges (by decide) (by decide)

example : exactRank 4 3 = indexSet 4 [0] 3 ∪ indexSet 4 [1] 1 :=
  (exact_pair_lists (by decide : 3 < 4) (r := 1) rfl le_rfl).2

example : ∃ e : rankThree.Vertex ≃o exactRank 3 2,
    ∀ i, RankLabel.Marks [] 0 0 regularBinary (threeLabel i) (e (rankThree.enum i)).val :=
  exact_two_diagram (by decide)

example : ∃ e : rankSix.Vertex ≃o exactRank 4 3,
    ∀ i, RankLabel.Marks [] 0 1 regularTernary (sixLabel i) (e (rankSix.enum i)).val :=
  exact_three_diagram (by decide)

example : Collision.inside (exactRank 100 3) = 6 :=
  exact_ambient_edges (by decide) (by decide) (by decide)

example : (List.range 7).map (fun i ↦ sizes (rankTable (i+1))) =
    [(1,0),(2,1),(3,2),(4,3),(5,5),(6,6),(7,7)] := rank_sizes

example : Kronecker.Listed (↥(rankStratum 8 5 6)) (rankTable 7) :=
  joint_listed (by decide) (by decide)

example : Kronecker.Listed (↥(exactRank 4 3)) (rankTable 6) :=
  exact_listed (by decide) (by decide) (by decide)

example (n b : ℕ) (a : Option ℕ) :
    (rankQuery n b a).graph.isSome ↔ (rankFamily n b a).Finite :=
  rankQuery_graph_iff n b a

example : TableCorrect (rankFamily 1 2 none) [] :=
  rankQuery_correct (by decide)

example : (regularBinary 0).val ∈ Determinants.stratum 2 1 := binary_roots 0

example : NamedCorrect (rankFamily 8 5 (some 6)) (rankTable 7) (rankMeaning 8 5 (some 6)) :=
  (rankQuery_certificate (n := 8) (b := 5) (a := some 6) (g := rankTable 7) rfl).2

example : ∃! x : rankFamily 8 5 (some 6),
    rankMeaning 8 5 (some 6) (0,.inr "raised") x.val :=
  (rankQuery_lookup (n := 8) (b := 5) (a := some 6) (g := rankTable 7) rfl _).mp
    (.tail _ (.head _))

example {x y : rankFamily 8 5 (some 6)}
    (hx : rankMeaning 8 5 (some 6) (0,.inr "raised") x.val)
    (hy : rankMeaning 8 5 (some 6) (0,.inr "O2") y.val) : Arrow x.val y.val :=
  (rankQuery_compare (g := rankTable 7) (x := x) (y := y) rfl hx hy).1.mp
    (by unfold edge; exact .tail _ (.head _))

example : (RankRequest.mk 8 5 none (some 6)).diagram = some (7,
    [("O1",["O2"]),("raised",["O2"]),("O2",["O3","O4"]),("O3",["O5"]),
      ("O4",["O5"]),("O5",["scalar"]),("scalar",[])]) := by decide

example : (RankRequest.mk 1 2 none none).diagram = some (0,[]) := by decide
example : (RankRequest.mk 8 5 none none).diagram = none := by decide
example : (RankRequest.mk 22 16 (some 2) none).diagram = none := by decide

example (q : RankRequest) (h : readRank false [8,5,6] = some q) :
    q.diagram.isSome ↔ q.family.Finite := (readRank_diagram h).1

example {n b : ℕ} {a : Option ℕ} (hf : (rankFamily n b a).Finite) :
    (rankFamily n b a).ncard ≤ 7 := rankFamily_card_le hf

example : Nonempty (rankFamily 8 5 (some 6) ≃o rankFamily 9 7 (some 9)) := by
  have h : (rankFamily 8 5 (some 6)).Finite := (rankQuery_graph_iff _ _ _).mp rfl
  have h' : (rankFamily 9 7 (some 9)).Finite := (rankQuery_graph_iff _ _ _).mp rfl
  apply (rankFamily_iso_iff h h').mpr
  exact (rank_card (by decide : Fits 8 5 6) (by decide)).trans
    (rank_card (by decide : Fits 9 7 9) (by decide)).symm

end RankDiagrams
