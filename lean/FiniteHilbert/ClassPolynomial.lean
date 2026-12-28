import FiniteHilbert.SelectedTables
import FiniteHilbert.VectorCode

/-!
# A complete polynomial invariant of the isomorphism class

Every radical table selected on the finite rational section contributes
one factor. The product does not distinguish the ordering of those
tables. The two degrees are bounded in terms of the radical dimension.
-/

noncomputable section
open HilbertModality FiniteHilbert.Moduli
namespace FiniteHilbert.Parameters

variable {H : HF} {a b : Classes H}

def sample (a : Classes H) := (selectedTables_finite a).toFinset

@[simp] theorem mem_sample {x : Table H} : x ∈ sample a ↔ x ∈ selectedTables a :=
  Set.Finite.mem_toFinset _

def classPolynomial (a : Classes H) : Polynomial (Polynomial ℂ) :=
  Codes.pack (sample a)

theorem classPolynomial_monic (a : Classes H) : (classPolynomial a).Monic :=
  Codes.pack_monic _

theorem classPolynomial_degree (a : Classes H) :
    (classPolynomial a).natDegree = (selectedTables a).ncard := by
  rw [classPolynomial,Codes.pack_degree,Set.ncard_eq_toFinset_card _ (selectedTables_finite a)]
  rfl

theorem degree_bounds (a : Classes H) :
    0 < (classPolynomial a).natDegree ∧
    (classPolynomial a).natDegree ≤ (lawSection (radicalDim H)).bound := by
  rw [classPolynomial_degree]
  exact ⟨(Set.ncard_pos (selectedTables_finite a)).mpr (selected_nonempty a),selected_bound a⟩

theorem entry_degree (a : Classes H) (j : ℕ) :
    ((classPolynomial a).coeff j).natDegree ≤
      (lawSection (radicalDim H)).bound * (radicalDim H)^3 := by
  apply (Codes.inner_degree (sample a) j).trans
  have he : Fintype.card (Tensor H) = (radicalDim H)^3 := by
    simp [Tensor,LawIndex,pow_succ,mul_assoc]
  apply Nat.mul_le_mul
  · rw [← Codes.pack_degree]
    exact (degree_bounds a).2
  rw [he]
  exact Nat.sub_le _ _

theorem classPolynomial_root (a : Classes H) (x : Table H) :
    (classPolynomial a).eval (Codes.vector x) = 0 ↔ x ∈ selectedTables a :=
  (Codes.pack_root _ _).trans mem_sample

theorem classPolynomial_injective : Function.Injective (classPolynomial (H := H)) := by
  intro a b he
  apply selected_complete.mp
  ext x
  rw [← classPolynomial_root,← classPolynomial_root,he]

theorem sample_map (σ : ℂ ≃+* ℂ) (a : Classes H) :
    (sample a).map (Codes.mapVector σ.toRingHom) = sample (twistOrder σ H a) := by
  ext x
  rw [Finset.mem_map,mem_sample,← selected_image]
  simp only [mem_sample]
  rfl

theorem classPolynomial_twist (σ : ℂ ≃+* ℂ) (a : Classes H) :
    classPolynomial (twistOrder σ H a) =
      (classPolynomial a).map (Polynomial.mapRingHom σ.toRingHom) := by
  rw [classPolynomial,classPolynomial,Codes.pack_map,sample_map]

end FiniteHilbert.Parameters
