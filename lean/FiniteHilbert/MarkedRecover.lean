import FiniteHilbert.MarkedVector
import FiniteHilbert.LongScalarRoots
import FiniteHilbert.RootInvariants

/-! A common vector even gives a match taking the first mark to the second. -/
noncomputable section
open HilbertModality hiding X
open Polynomial FiniteHilbert.Terminal
namespace FiniteHilbert.BinaryForms.Marked

variable {d : ℕ} {u v : Vec d} {a b : ℂ} {p q : ℂ[X]}

theorem product_permutation (h : ∀ z : ℂ, (∏ i, (1 + u i * z)) = ∏ i, (1 + v i * z)) :
    ∃ σ : Equiv.Perm (Fin d), u = v ∘ σ := by
  apply LongScalar.split_eq
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
  intro z hz
  change z ≠ 0 at hz
  have he (x : Vec d) :
      (LongScalar.split x).eval z = (∏ _i : Fin d, z) * ∏ i, (1 + x i * (-1/z)) := by
    rw [LongScalar.split_eval,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  change (LongScalar.split u).eval z = (LongScalar.split v).eval z
  rw [he,he,h]

theorem recover {t w c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, (polynomial u a).eval (t+w*z) = c*(polynomial v b).eval z) :
    ∃ σ : Equiv.Perm (Fin d), ∀ i,
      (u i-a)*w = (v (σ i)-b)*(1+(u i-a)*t) := by
  have h₀ : ∏ i, (1+(u i-a)*t) = c := by simpa [value] using h 0
  have hn (i) : 1+(u i-a)*t ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (h₀.symm ▸ hc : ∏ j, (1+(u j-a)*t) ≠ 0) i (Finset.mem_univ _)
  let r : Vec d := fun i ↦ (u i-a)*w/(1+(u i-a)*t)
  let s : Vec d := fun i ↦ v i-b
  have hh (z : ℂ) : ∏ i, (1+r i*z) = ∏ i, (1+s i*z) := by
    apply mul_left_cancel₀ hc
    have h₁ := h z
    rw [value,value] at h₁
    refine Eq.trans ?_ h₁
    rw [← h₀,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [r]
    field_simp [hn i]
    ring
  obtain ⟨σ,hσ⟩ := product_permutation hh
  exact ⟨σ,fun i ↦ (div_eq_iff (hn i)).mp (congrFun hσ i)⟩



theorem same_vector {i j : Fin d} : vector u i = vector v j ↔
    ∃ σ : Equiv.Perm (Fin d), v ∘ σ ∈ images u ∧ σ i = j := by
  refine ⟨fun h ↦ ?_,fun ⟨σ,hs,he⟩ ↦ he ▸ vector_match σ hs i⟩
  obtain ⟨t,w,c,hw,hc,he⟩ := vector_eq.mp h.symm
  obtain ⟨σ,hσ⟩ := recover hc he
  have hj : v (σ i) = v j := by
    exact sub_eq_zero.mp (by simpa only [sub_self,zero_mul,add_zero,mul_one] using (hσ i).symm)
  let τ := σ.trans (Equiv.swap (σ i) j)
  have ht : v ∘ τ = v ∘ σ := by
    funext r
    simp only [τ,Function.comp_apply,Equiv.trans_apply]
    by_cases h₁ : σ r = σ i
    · simp [h₁,hj]
    by_cases h₂ : σ r = j
    · simp [h₂,hj]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  refine ⟨τ,?_,by simp [τ]⟩
  rw [ht]
  apply (descent (RingHom.id ℂ) u (v ∘ σ)).mpr
  refine ⟨v j*t+w,v j*(1-u i*t)-u i*w,t,1-u i*t,?_,fun r ↦ ?_⟩
  · apply sub_ne_zero.mp
    convert hw using 1
    ring
  simp only [Function.comp_apply]
  linear_combination hσ r

theorem same_mult {i j : Fin d} (h : vector u i = vector v j) : mult u i = mult v j := by
  obtain ⟨σ,hs,rfl⟩ := same_vector.mp h
  rw [← mult_perm v σ,images.mult_eq hs]

end FiniteHilbert.BinaryForms.Marked
