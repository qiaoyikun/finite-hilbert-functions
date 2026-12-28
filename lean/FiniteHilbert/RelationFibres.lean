import FiniteHilbert.Neighbours
import FiniteHilbert.FamilyMax
import HilbertModality.FiberInduction

/-!
# The finite-fibre locus of a constructible class relation

A union of j-dimensional orbits contains finitely many classes exactly
when its set of tables is empty or of dimension j. This detects finiteness
without quantifying a bound on the number of classes.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H K : HF} {R : Classes H → Classes K → Prop}

theorem of_table_set {P : Table H → Prop} {S : Set (Classes H)}
    (hc : ConstructibleSet {x | P x})
    (hp : ∀ (x : Table H) (a : Classes H), Encodes x a → (P x ↔ a ∈ S)) :
    Constructible S := by
  unfold Constructible
  convert (constructible_X H).inter hc using 1
  ext x
  rw [tables_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    refine ⟨?_,(hp x a he).mpr ha⟩
    obtain ⟨u,rfl,_⟩ := he
    exact ⟨_,u.property,rfl⟩
  rintro ⟨⟨u,hu,rfl⟩,h⟩
  let b : Locus H := ⟨u,hu⟩
  exact ⟨_,(hp _ _ (encodes_law b)).mp h,encodes_law b⟩

theorem Constructible.all {α : Type} [Finite α] {P : Classes H → α → Prop}
    (hc : ∀ i, Constructible {a | P a i}) :
    Constructible {a | ∀ i, P a i} := by
  refine of_table_set (P := fun x ↦ ∀ i,
    x ∈ lawCoordinates '' Presentation.laws {a | P a i}) ?_ ?_
  · convert constructible_iInter (fun i ↦ (show ConstructibleSet _ from hc i)) using 1
    ext x
    exact Set.mem_iInter.symm
  intro x a he
  exact forall_congr' fun i ↦ he.mem_iff _

theorem ConstructibleRel.restrict_right (h : ConstructibleRel R)
    {S : Set (Classes K)} (hs : Constructible S) :
    ConstructibleRel (fun a b ↦ R a b ∧ b ∈ S) := by
  refine of_affine (P := fun x y ↦ y ∈ pairLaws R x ∧
    y ∈ lawCoordinates '' Presentation.laws S) ?_ ?_
  · exact ConstructibleSet.inter h (ConstructibleSet.preimage hs
      (f := fun z : Tensor H ⊕ Tensor K → ℂ ↦ z ∘ Sum.inr) fun _ ↦ PolyOn.coord id _)
  exact fun a b ↦ and_congr (pair_iff _ (encodes_law a) (encodes_law b))
    ((encodes_law b).mem_iff S)

theorem pairLaws_section (R : Classes H → Classes K → Prop)
    {x : Table H} {a : Classes H} (he : Encodes x a) :
    pairLaws R x = lawCoordinates '' Presentation.laws {b | R a b} := by
  ext y
  rw [tables_iff]
  exact ⟨fun ⟨_,b,h',hb,hr⟩ ↦ ⟨b,h'.unique he ▸ hr,hb⟩,
    fun ⟨b,hr,hb⟩ ↦ ⟨a,b,he,hb,hr⟩⟩

theorem finite_stratum_iff {S : Set (Classes K)} {j : ℕ} (hs : S ⊆ stratum K j) :
    S.Finite ↔ ¬ (lawCoordinates '' Presentation.laws S).Nonempty ∨
      lawDim (Presentation.laws S) = natDim j := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun hn ↦ ?_
    obtain ⟨x,hx⟩ := not_not.mp hn
    obtain ⟨a,ha,_⟩ := (tables_iff S x).mp hx
    obtain ⟨b,hb,he,_⟩ := Presentation.family_max h ⟨a,ha⟩
    exact he.trans (congrArg natDim (hs hb))
  intro h
  by_contra hi
  have hd := positive_excess hi hs
  rcases h with he|he
  · exact he (Fibers.nonempty_of_dim hd)
  exact (Nat.not_succ_le_self j) (natDim_le_natDim.mp (hd.trans he.le))


theorem ConstructibleRel.finite_in_stratum (h : ConstructibleRel R) (j : ℕ) :
    Constructible {a | ({b | R a b} ∩ stratum K j).Finite} := by
  let P (a : Classes H) (b : Classes K) := R a b ∧ b ∈ stratum K j
  have hp : ConstructibleRel P := h.restrict_right (constructible_stratum K j)
  refine of_table_set (P := fun x ↦ ¬ (pairLaws P x).Nonempty ∨
    affineDim (pairLaws P x) = natDim j) ?_ ?_
  · exact (ConstructibleSet.project hp).compl.union
      ((Fibers.decomposition _ hp).stratum j)
  intro x a he
  dsimp only
  rw [pairLaws_section P he]
  exact (finite_stratum_iff (S := {b | R a b} ∩ stratum K j) Set.inter_subset_right).symm

theorem ConstructibleRel.finite_locus (h : ConstructibleRel R) :
    Constructible {a | {b | R a b}.Finite} := by
  let D := Set.range (orbitDimension (H := K))
  letI := (dimensions_finite K).to_subtype
  convert Constructible.all (P := fun a j ↦ ({b | R a b} ∩ stratum K (j : D).val).Finite)
    (fun j ↦ h.finite_in_stratum j.val) using 1
  ext a
  refine ⟨fun ha j ↦ Set.Finite.inter_of_left ha _,fun ha ↦ ?_⟩
  refine finite_of_strata _ fun j ↦ ?_
  by_cases hj : j ∈ D
  · exact ha ⟨j,hj⟩
  exact Set.finite_empty.subset fun b hb ↦ False.elim (hj ⟨b,hb.2⟩)

end FiniteHilbert.Moduli
