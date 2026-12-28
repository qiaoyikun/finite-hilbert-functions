import FiniteHilbert.ChartPairs
import FiniteHilbert.PrimeOrbitPoint

/-! Bound the degree of the scalar obtained by taking a square root. -/
noncomputable section
open HilbertModality FiniteHilbert.BinaryForms
namespace FiniteHilbert.Segre.Four.Chart

open scoped Classical
variable {K : Type*} [Field K] [CharZero K]
  {a b c d l m : K} {u v : Fin 4 → K}
variable {x y : ℂ} {s : Vec 4} {t : Parameter}
variable {k : Subfield ℂ}
open Parameters Descent
open IntermediateField Module
variable {r z : ℂ} {σ : ℂ ≃+* ℂ} {E : IntermediateField k ℂ}

theorem square_degree (h : x^2 ∈ k) :
    finrank k (adjoin k {x}) = if x ∈ k then 1 else 2 := by
  have hs : scalarOrbit k x ⊆ pair x := by
    rintro _ ⟨σ,hσ,rfl⟩
    change σ x ^ 2 = x ^ 2
    rw [← map_pow,hσ.1 _ h]
  have hf := (pair_finite _).subset hs
  rw [(scalar_degree hf).2]
  split
  · exact scalar_one.mpr (by assumption)
  rename_i hn
  have hx : x ≠ 0 := fun e ↦ hn (e.symm ▸ k.zero_mem)
  have hu := Set.ncard_le_ncard hs (pair_finite _)
  rw [pair_card hx] at hu
  have hl := (Set.ncard_pos hf).mpr ⟨x,self_scalar _ _⟩
  have he := mt (scalar_one (x := x) (k := k)).mp hn
  omega

theorem twice_dvd (h : x^2 ∈ k) (hn : x ∉ k) (he : x ∈ E) : 2 ∣ finrank k E := by
  have hd := finrank_dvd_of_le_right (adjoin_simple_le_iff.mpr he)
  rwa [square_degree h,if_neg hn] at hd

end FiniteHilbert.Segre.Four.Chart
