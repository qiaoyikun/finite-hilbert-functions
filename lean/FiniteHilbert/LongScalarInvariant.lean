import FiniteHilbert.LongScalarWeights

/-! An invariant polynomial representative of every class, for all long scalar tails. -/
noncomputable section
open HilbertModality hiding X
open Module Polynomial FiniteHilbert.Parameters
namespace FiniteHilbert.LongScalar

variable {d e r l : ℕ} {u v : Vec r}

variable (hd : 2 ≤ d) (hl : d < e)
variable {k : Subfield ℂ} {a : Classes (hilbert d e)} {p : ℂ[X]}


/-- A centered monic representative, or the zero polynomial. -/
def Reduced (p : ℂ[X]) : Prop :=
  p = 0 ∨ ∃ r, ∃ u : Vec r, (∑ i, u i) = 0 ∧ p = split u

theorem invariant_polynomial (a : Classes (hilbert d e)) :
    ∃ p : ℂ[X], p.natDegree ≤ d-2 ∧ Reduced p ∧ a = atPolynomial hd hl.le p ∧
      ∀ σ : ℂ ≃+* ℂ, twistOrder σ _ a = a → p.map σ.toRingHom = p := by
  rcases normal hd hl a with rfl|⟨r,hr,u,rfl⟩
  · exact ⟨0,by simp,.inl rfl,rfl,fun _ _ ↦ Polynomial.map_zero _⟩
  obtain ⟨v,hv,he⟩ := centered hd hl hr u
  rw [he]
  obtain ⟨b,hb,h⟩ := fixed_split v
  let w : Vec r := fun i ↦ b*v i
  have hw : ∑ i, w i = 0 := by simp [w,← Finset.mul_sum,hv]
  refine ⟨split w,by simpa using hr,.inr ⟨r,w,hw,rfl⟩,?_,fun σ hs ↦ ?_⟩
  · exact (algebra_eq hd hl hr).mpr ⟨0,b,Equiv.refl _,hb,fun i ↦ by simp [w]⟩
  obtain ⟨c,hc⟩ := exists_dilation hd hl hr hv hs
  exact h σ c hc

end FiniteHilbert.LongScalar
