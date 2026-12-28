import FiniteHilbert.RelationFibres
import FiniteHilbert.AffineSizes

/-!
# Witnessing distinct isomorphism classes in a fibre

An embedding of Fin n into the fibre is witnessed by n tables in
the fibre with pairwise distinct orbits, including the case n = 0.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H K : HF} {R : Classes H → Classes K → Prop} {n : ℕ}

private def enough (R : Classes H → Classes K → Prop) (n : ℕ) (x : Table H) :=
  Uniform.separated (pairLaws R) (pairLaws Eq) n x

private theorem enough_iff (R : Classes H → Classes K → Prop) (n : ℕ)
    {a : Classes H} {x : Table H} (ha : Encodes x a) :
    enough R n x ↔ Nonempty (Fin n ↪ {b // R a b}) := by
  constructor
  · rintro ⟨v,hv,hn⟩
    choose c b hc hb hR using hv
    let f (i : Fin n) : {b // R a b} := ⟨b i,(hc i).unique ha ▸ hR i⟩
    have hi : Function.Injective f := by
      intro i j he
      by_contra h
      exact hn i j h ((pair_iff Eq (hb i) (hb j)).mpr (congrArg Subtype.val he))
    exact ⟨⟨f,hi⟩⟩
  rintro ⟨f⟩
  refine ⟨fun p ↦ lawCoordinates (rep (f p.1).val).val p.2,
    fun i ↦ (pair_iff R ha (encodes_rep (f i).val)).mpr (f i).property,?_⟩
  intro i j h he
  exact h (f.injective (Subtype.ext
    ((pair_iff Eq (encodes_rep (f i).val) (encodes_rep (f j).val)).mp he)))

private theorem constructible_enough (h : ConstructibleRel R) (n : ℕ) :
    ConstructibleSet {x | enough R n x} :=
  Uniform.separated_def (R := pairLaws R) (D := pairLaws Eq) h (isomorphism_graph K) n

theorem ConstructibleRel.atLeast (h : ConstructibleRel R) (n : ℕ) :
    Constructible {a | Nonempty (Fin n ↪ {b // R a b})} :=
  of_table_set (constructible_enough h n) fun _ _ ↦ enough_iff R n


open scoped ENat

theorem fibre_size_iff {A : Type*} {S : Set A} {n : ℕ} :
    S.encard = n ↔
      (S.Finite ∧ Nonempty (Fin n ↪ S)) ∧ ¬ Nonempty (Fin (n+1) ↪ S) := by
  by_cases hf : S.Finite
  · rw [Uniform.embedding_iff hf,Uniform.embedding_iff hf,← hf.cast_ncard_eq,ENat.coe_inj]
    exact ⟨fun e ↦ ⟨⟨hf,e.ge⟩,by omega⟩,fun ⟨⟨_,h⟩,k⟩ ↦ by omega⟩
  rw [Set.encard_eq_top_iff.mpr hf]
  simp [hf]

theorem ConstructibleRel.card_locus (h : ConstructibleRel R) (m : ℕ∞) :
    Constructible {a | {b | R a b}.encard = m} := by
  induction m using ENat.recTopCoe with
  | top =>
    convert (constructible_closed (H := H) isClosed_univ).diff h.finite_locus using 1
    ext a
    simp [Set.Infinite]
  | coe n =>
    convert (h.finite_locus.inter (h.atLeast n)).diff (h.atLeast (n+1)) using 1
    exact Set.ext fun _ ↦ fibre_size_iff

end FiniteHilbert.Moduli
