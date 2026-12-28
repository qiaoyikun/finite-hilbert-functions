import FiniteHilbert.ExtremeStrata
import FiniteHilbert.MonomialClosed

/-!
# Infinite Hasse diagrams

On every infinite locus there is a continuum of incomparable classes
with exactly the same finite nonempty set of strict specializations.
In particular some vertex receives continuum many immediate arrows.
-/

noncomputable section
open HilbertModality
namespace FiniteHilbert.Moduli

variable {H : HF}

/-- Infinitely many closed classes are impossible at a fixed Hilbert function. -/
theorem common_nonempty {S U : Set (Classes H)}
    (he : Nonempty (S ≃ ℂ)) (hl : ∀ a ∈ S, Set.Iio a = U) : U.Nonempty := by
  by_contra hn
  have hu := Set.not_nonempty_iff_eq_empty.mp hn
  have hs : S ⊆ {a : Classes H | ClosedOrbit a} := fun a ha ↦
    (closedOrbit_iff a).mpr (Set.Iio_eq_empty_iff.mp ((hl a ha).trans hu))
  have hfin := (Set.finite_coe_iff.mp (Monomial.closed_finite H)).subset hs
  letI := hfin.to_subtype
  exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℂ)) (Finite.of_equiv _ he.some)

/-- All members have the same strict lower set and all cover a single
fixed target. The indexing by complex numbers is set-theoretic. -/
theorem common_boundary (H : HF) [Infinite (Classes H)] :
    ∃ (j : ℕ) (S U : Set (Classes H)) (b : Classes H),
      Nonempty (S ≃ ℂ) ∧ S ⊆ stratum H j ∧ IsAntichain (· ≤ ·) S ∧
      U.Finite ∧ b ∈ U ∧ ∀ a ∈ S, Set.Iio a = U ∧ Arrow a b := by
  obtain ⟨j,S,U,he,hd,ha,hf,hl⟩ := common_lower H
  obtain ⟨b,hb,hmax⟩ := hf.exists_maximal (common_nonempty he hl)
  refine ⟨j,S,U,b,he,hd,ha,hf,hb,fun a h ↦ ⟨hl a h,?_,?_⟩⟩
  · rwa [← hl a h] at hb
  intro c hbc hca
  exact hbc.not_ge (hmax (by rwa [← hl a h]) hbc.le)

theorem infinite_arrows (H : HF) [Infinite (Classes H)] :
    ∃ b : Classes H, Nonempty ({a : Classes H // Arrow a b} ≃ ℂ) := by
  obtain ⟨_,S,_,b,he,_,_,_,_,h⟩ := common_boundary H
  exact ⟨b,continuum_of_subset (S := {a | Arrow a b}) (fun a ha ↦ (h a ha).2) he⟩

theorem edge_continuum (H : HF) [Infinite (Classes H)] :
    Nonempty (Edges (Classes H) ≃ ℂ) := by
  obtain ⟨b,⟨f⟩⟩ := infinite_arrows H
  obtain ⟨g⟩ := infinite_classes_continuum (H := H) inferInstance
  let l : ℂ → Edges (Classes H) := fun t ↦ ⟨((f.symm t).val,b),(f.symm t).property⟩
  have hl : Function.Injective l := fun _ _ e ↦ f.symm.injective (Subtype.ext
    (congrArg (fun p : Edges (Classes H) ↦ p.val.1) e))
  let r : Edges (Classes H) → ℂ × ℂ := fun p ↦ (g p.val.1,g p.val.2)
  have hr : Function.Injective r := fun _ _ e ↦ Subtype.ext
    (Prod.ext (g.injective (congrArg Prod.fst e)) (g.injective (congrArg Prod.snd e)))
  obtain ⟨p⟩ : Nonempty ((ℂ × ℂ) ≃ ℂ) := Cardinal.eq.mp (by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk ℂ)])
  exact Function.Embedding.antisymm ⟨p ∘ r, p.injective.comp hr⟩ ⟨l,hl⟩

/-- Local countability on the incoming side detects finite type. -/
theorem finite_iff_countable_incoming (H : HF) :
    Finite (Classes H) ↔ ∀ b : Classes H, Countable {a : Classes H // Arrow a b} := by
  constructor
  · intro h _
    infer_instance
  intro h
  by_contra! hn
  letI := not_finite_iff_infinite.mp hn
  obtain ⟨b,⟨e⟩⟩ := infinite_arrows H
  letI := h b
  letI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  exact not_countable (Countable.of_equiv _ e)

theorem finite_iff_finite_incoming (H : HF) :
    Finite (Classes H) ↔ ∀ b : Classes H, Finite {a : Classes H // Arrow a b} := by
  refine ⟨fun h _ ↦ by infer_instance,fun h ↦ (finite_iff_countable_incoming H).mpr ?_⟩
  intro b
  letI := h b
  infer_instance

/-- The off-list part of the classification, with the number of edges
and the valency of one of the vertices. -/
theorem off_list_edges (ha : Admissible H) (h : ¬ FiniteShape H) :
    Nonempty (Edges (Classes H) ≃ ℂ) ∧
      ∃ b : Classes H, Nonempty ({a : Classes H // Arrow a b} ≃ ℂ) := by
  letI := not_finite_iff_infinite.mp (mt (finite_classes_iff_shape ha).mp h)
  exact ⟨edge_continuum H,infinite_arrows H⟩

end FiniteHilbert.Moduli
