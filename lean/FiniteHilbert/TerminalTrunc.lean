import FiniteHilbert.TerminalProfile
import HilbertModality.TruncationRanks
import HilbertModality.IdealGeometry

/-!
# Last-layer ranks and their invariance under a change of truncation
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module
namespace FiniteHilbert.Terminal

variable {H K : HF}

abbrev W (H : HF) := power H (lastDegree H)
def lastSize (H : HF) := (H.drop (lastDegree H)).sum

/-- The same constant defect in the rank of each positive power. -/
structure Shape (H : HF) (r : ℕ) : Prop where
  well : wellFormed H = true
  degree : 2 ≤ lastDegree H
  ranks : ∀ i : ℕ, 1 ≤ i → i ≤ lastDegree H →
    finrank ℂ (power H i) = (H.drop i).sum + r

structure Paired (H K : HF) : Prop where
  letters : embDim H = embDim K
  degree : lastDegree H = lastDegree K
  left : Shape H (lastSize K)
  right : Shape K (lastSize H)

theorem Paired.flip (h : Paired H K) : Paired K H :=
  ⟨h.letters.symm,h.degree.symm,h.right,h.left⟩

theorem Shape.size {r : ℕ} (h : Shape H r) :
    finrank ℂ (W H) = lastSize H + r :=
  h.ranks _ (by have := h.degree; omega) le_rfl

private def agree {n m d e : ℕ} (h : n = m) (k : d = e) :
    (Poly n ⧸ variableIdeal n ^ (d+1)) ≃ₐ[ℂ] (Poly m ⧸ variableIdeal m ^ (e+1)) := by
  subst n d
  exact AlgEquiv.refl

def truncEquiv (hn : embDim H = embDim K) (hd : lastDegree H = lastDegree K) :
    Trunc H ≃ₐ[ℂ] Trunc K := agree hn hd

theorem carries_plus (f : Trunc H ≃ₐ[ℂ] Trunc K) {x : Trunc H} (hx : x ∈ plusIdeal H) :
    f x ∈ plusIdeal K := by
  have := nontrivial_trunc K
  exact mem_plusIdeal_of_not_isUnit ((isNilpotent_of_mem_plusIdeal hx).map f).not_isUnit

theorem carries_power (f : Trunc H ≃ₐ[ℂ] Trunc K) (i : ℕ) :
    (power H i).map f.toLinearEquiv.toLinearMap = power K i := by
  have h : Ideal.map f.toRingEquiv.toRingHom (plusIdeal H) = plusIdeal K := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact carries_plus f hx
    exact fun hy ↦ ⟨_,carries_plus f.symm hy,f.apply_symm_apply _⟩
  ext y
  change (∃ x ∈ plusIdeal H ^ i, f x = y) ↔ y ∈ plusIdeal K ^ i
  rw [← h,← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f.toRingEquiv.toRingHom f.surjective]
  rfl

theorem same_ranks (hn : embDim H = embDim K) (hd : lastDegree H = lastDegree K) (i : ℕ) :
    finrank ℂ (power H i) = finrank ℂ (power K i) := by
  let f := truncEquiv hn hd
  rw [← carries_power f i]
  exact (Submodule.equivMapOfInjective _ f.toLinearEquiv.injective (power H i)).finrank_eq


variable {n d q r : ℕ}

@[simp] theorem last_size (n d q) : lastSize (profile n d q) = q := by
  rw [lastSize,degree,tail_sum _ _ le_rfl,
    List.drop_eq_nil_of_le (by simp : (lower n d).length ≤ d)]
  simp

theorem shape (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q)
    (hs : q + r = monomialCount n d) : Shape (profile n d q) r := by
  refine ⟨well hn hd hq,by rwa [degree],fun i _ hi ↦ ?_⟩
  rw [degree] at hi
  have he := same_ranks ((emb n q hd).trans (emb n (monomialCount n d) hd).symm)
    (by simp) i
  rw [he,rank_full (full hn hd),tail_sum _ _ hi,tail_sum _ _ hi,← hs,Nat.add_assoc]

theorem paired (hn : 0 < n) (hd : 2 ≤ d) (hq : 0 < q) (hr : 0 < r)
    (hs : q + r = monomialCount n d) : Paired (profile n d q) (profile n d r) := by
  refine ⟨(emb _ _ hd).trans (emb _ _ hd).symm,by simp,?_,?_⟩
  · rw [last_size]
    exact shape hn hd hq hs
  rw [last_size]
  exact shape hn hd hr ((Nat.add_comm _ _).trans hs)

end FiniteHilbert.Terminal
