import FiniteHilbert.MovingHyperplane
import FiniteHilbert.FlowForms

/-!
# Linear systems on homogeneous forms

Fix a derivation D and a matrix B. The solutions of D f = B f
are determined by their restriction to a hyperplane moved by D.
-/
noncomputable section
open HilbertModality HilbertModality.PlaneCubic Module MvPolynomial
namespace FiniteHilbert.Terminal.Flow

variable {n d r : ℕ}

abbrev Square (r : ℕ) := Fin r → Fin r → ℂ

def solutions (D : Derivation ℂ (Poly n) (Poly n)) (B : Square r) (d : ℕ) :
    Submodule ℂ (Fin r → Forms n d) where
  carrier := {f | ∀ i, D (f i).val = ∑ j, B i j • (f j).val}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i
    simp only [Pi.add_apply,Submodule.coe_add,map_add,hf i,hg i,smul_add,Finset.sum_add_distrib]
  smul_mem' := by
    intro c f hf i
    simp only [Pi.smul_apply,Submodule.coe_smul,D.map_smul,hf i,Finset.smul_sum,
      smul_comm c (B i _)]

variable {L : Poly n} {D : Derivation ℂ (Poly n) (Poly n)} {B : Square r}

theorem solution_zero (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    {f : Fin r → Forms n d} (hf : f ∈ solutions D B d) (hv : ∀ i, L ∣ (f i).val) :
    f = 0 := by
  let S := Submodule.span ℂ (Set.range fun i ↦ (f i).val)
  have hi : S ≤ S.comap D.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change D (f i).val ∈ S
    rw [hf i]
    exact S.sum_mem fun j _ ↦ S.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  have hv' : S ≤ (Ideal.span {L}).restrictScalars ℂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_span_singleton.mpr (hv i)
  have hz := hyperplane_zero hl hn hm S (fun _ h ↦ hi h)
    (fun _ h ↦ Ideal.mem_span_singleton.mp (hv' h))
  funext i
  have h : (f i).val ∈ S := Submodule.subset_span (Set.mem_range_self i)
  rw [hz,Submodule.mem_bot] at h
  exact Subtype.ext h

theorem solution_dimension (hl : L.IsHomogeneous 1) (hn : L ≠ 0) (hm : ¬ L ∣ D L)
    (B : Square r) (d : ℕ) :
    finrank ℂ (solutions D B (d+1)) + r * monomialCount n d ≤
      r * monomialCount n (d+1) := by
  let U := solutions D B (d+1)
  let V := LinearMap.range (timesLinear hl d r)
  have h : Disjoint U V := by
    apply Submodule.disjoint_def.mpr
    rintro _ hf ⟨g,rfl⟩
    exact solution_zero hl hn hm hf fun i ↦ dvd_mul_left _ _
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [h.eq_bot,finrank_bot,add_zero] at he
  have hv : finrank ℂ V = r * monomialCount n d :=
    (LinearMap.finrank_range_of_inj (timesLinear_injective hl hn d r)).trans (vector_size n d r)
  rw [← hv,← he,← vector_size]
  exact Submodule.finrank_le _

end FiniteHilbert.Terminal.Flow
