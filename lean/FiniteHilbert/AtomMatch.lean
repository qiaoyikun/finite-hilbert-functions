import FiniteHilbert.AtomIsomorphisms

/-!
# Matching two exact neighbourhoods of equal size

An infinite neighbourhood has the cardinality of the field. The
argument also covers the empty and singleton cases.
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

theorem exact_card (J : Finset ℕ) : (exactSet h J).encard =
    if Exact.Fits d J 4 then ⊤ else if Exact.Fits d J 3 then 1 else 0 :=
  (Set.encard_congr (exactEquiv h J)).trans (Exact.size D h J)

theorem exact_large (ht : (exactSet h J).encard = ⊤) : Nonempty (↥(exactSet h J) ≃ k) := by
  have hf : Exact.Fits d J 4 := by
    rw [exact_card] at ht
    by_contra hn
    rw [if_neg hn] at ht
    split at ht <;> simp at ht
  obtain ⟨e⟩ := Exact.large D h hf
  exact ⟨(exactEquiv h J).trans e⟩

theorem match_size (e : k ≃ K) {I J : Finset ℕ}
    (he : (exactSet h I).encard = (exactSet g J).encard) :
    Nonempty (↥(exactSet h I) ≃ ↥(exactSet g J)) := by
  have ht : (exactSet h I).encard = ⊤ ∨ (exactSet h I).encard = 1 ∨
      (exactSet h I).encard = 0 := by
    rw [exact_card]
    split_ifs <;> simp
  rcases ht with ht | ht | ht
  · obtain ⟨f⟩ := exact_large h ht
    obtain ⟨t⟩ := exact_large g (he.symm.trans ht)
    exact ⟨(f.trans e).trans t.symm⟩
  · obtain ⟨a,ha⟩ := Set.encard_eq_one.mp ht
    obtain ⟨b,hb⟩ := Set.encard_eq_one.mp (he.symm.trans ht)
    rw [ha,hb]
    exact ⟨(Equiv.Set.singleton.{1} _).trans (Equiv.Set.singleton _).symm⟩
  rw [Set.encard_eq_zero.mp ht,Set.encard_eq_zero.mp (he.symm.trans ht)]
  exact ⟨(Equiv.Set.empty _).trans (Equiv.Set.empty _).symm⟩

theorem exact_empty (hn : ¬ Labels d J) : exactSet h J = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨x,hx⟩
  obtain ⟨u,_,hs,rfl⟩ := (exact_iff h x).mp hx
  exact hn (Exact.valid_sizes hs)

theorem matching_of_codes {p : Equiv.Perm ℕ} (hp : Admissible d p) (e : k ≃ K)
    (hc : ∀ J, Labels d J → (exactSet h J).encard = (exactSet g (J.image p)).encard) :
    Nonempty (Matching h g p) := by
  refine ⟨fun J ↦ (match_size h g e ?_).some⟩
  by_cases hv : Labels d J
  · exact hc _ hv
  have hf : ¬ Labels d (J.image p) := fun h' ↦ hv fun i hi ↦
    (hp.valid i).mpr (h' _ (Finset.mem_image_of_mem _ hi))
  rw [exact_empty h hv,exact_empty g hf,Set.encard_empty,Set.encard_empty]

end FiniteHilbert.BinaryForms.Common
