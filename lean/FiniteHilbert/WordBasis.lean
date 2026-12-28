import FiniteHilbert.Specialization
import HilbertModality.BinarySpan

/-!
# Multiplication tables in a word basis

The degree index starts at zero, so a word w of degree j+1 has index j.
Power j means the (j+1)-st power of the radical, as in the companion library.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Words

variable {ι : Type} {d : ℕ} (B : Basis ι ℂ (Vec d))

def table (m : ι → ι → Vec d) : Law d :=
  B.constr ℂ fun i ↦ B.constr ℂ (m i)

@[simp] theorem table_apply (m : ι → ι → Vec d) (i j : ι) :
    table B m (B i) (B j) = m i j := by simp only [table, Basis.constr_basis]

theorem comm {β : Law d} (h : ∀ i j, β (B i) (B j) = β (B j) (B i)) (u v : Vec d) :
    β u v = β v u := by
  have e : β = β.flip := B.ext fun i ↦ B.ext fun j ↦ h i j
  exact DFunLike.congr_fun (DFunLike.congr_fun e u) v

theorem assoc [Fintype ι] {β : Law d}
    (h : ∀ i j k, β (β (B i) (B j)) (B k) = β (B i) (β (B j) (B k))) (u v w : Vec d) :
    β (β u v) w = β u (β v w) := by
  rw [← B.sum_repr u, ← B.sum_repr v, ← B.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, h]

def layer (deg : ι → ℕ) (t : ℕ) :=
  Submodule.span ℂ (B '' {i | t ≤ deg i})

theorem word_mem (deg : ι → ℕ) (i : ι) {t : ℕ} (hi : t ≤ deg i) :
    B i ∈ layer B deg t :=
  Submodule.subset_span ⟨i, hi, rfl⟩

theorem layer_rank [Fintype ι] (deg : ι → ℕ) (t : ℕ) :
    finrank ℂ (layer B deg t) = Nat.card {i : ι // t ≤ deg i} := by
  classical
  have e : B '' {i | t ≤ deg i} =
      Set.range (B ∘ (Subtype.val : {i : ι // t ≤ deg i} → ι)) := by
    ext x
    exact ⟨fun ⟨i,h,e⟩ ↦ ⟨⟨i,h⟩,e⟩, fun ⟨i,e⟩ ↦ ⟨_,i.property,e⟩⟩
  rw [layer, e, finrank_span_eq_card (B.linearIndependent.comp _ Subtype.val_injective),
    Nat.card_eq_fintype_card]

theorem powers [Fintype ι] {β : Law d} (deg : ι → ℕ)
    (step : ∀ i j, β (B i) (B j) ∈ layer B deg (deg j+1))
    (reach : ∀ i, ∀ t ≤ deg i, B i ∈ powerFromOne β t) (t : ℕ) :
    powerFromOne β t = layer B deg t := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · induction t with
    | zero =>
      simp only [layer, Nat.zero_le, Set.setOf_true, Set.image_univ, B.span_eq, le_top]
    | succ t ih =>
      rw [powerFromOne]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,y,hy,rfl⟩
      have ha (j : ι) (hj : t ≤ deg j) : β x (B j) ∈ layer B deg (t+1) := by
        rw [← B.sum_repr x, map_sum, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul, LinearMap.smul_apply]
        exact Submodule.smul_mem _ _ (Submodule.span_mono
          (Set.image_mono (show {k | deg j+1 ≤ deg k} ⊆ {k | t+1 ≤ deg k} from
            fun _ hk ↦ (Nat.succ_le_succ hj).trans hk)) (step i j))
      have hs : layer B deg t ≤ (layer B deg (t+1)).comap (β x) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,hj,rfl⟩
        exact ha j hj
      exact hs (ih hy)
  rintro _ ⟨i,hi,rfl⟩
  exact reach _ _ hi

theorem models [Fintype ι] {A : LocalModel} {β : Law d}
    (f : Vec d →ₗ[ℂ] A.carrier)
    (hr : LinearMap.range f = powerSpace A 1) (hd : finrank ℂ (powerSpace A 1) = d)
    (h : ∀ i j, f (β (B i) (B j)) = f (B i) * f (B j)) :
    ModelsLaw A β := by
  refine ⟨f, ?_, hr, ?_⟩
  · have he := f.finrank_range_add_finrank_ker
    rw [hr, hd, show finrank ℂ (Vec d) = d by simp [Vec]] at he
    exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  intro u v
  rw [← B.sum_repr u, ← B.sum_repr v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]

end FiniteHilbert.Words
