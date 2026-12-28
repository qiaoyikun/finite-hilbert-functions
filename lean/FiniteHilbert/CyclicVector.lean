import FiniteHilbert.DualEquation

/-!
# A cyclic vector for an operator with one-dimensional eigenspaces

Normalize one eigenfunctional for each eigenvalue of the dual
operator to take value 1 on a single vector. Its invariant span
has no nonzero eigenfunctional in the annihilator.
-/
noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Terminal.Cubic

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {A : Module.End ℂ V} {t : ℂ}

variable [FiniteDimensional ℂ V]

theorem separates (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) :
    ∃ v : V, ∀ t (f : Dual ℂ V), Module.End.HasEigenvector A.dualMap t f → f v ≠ 0 := by
  let B : Module.End ℂ (Dual ℂ V) := A.dualMap
  let S := {t | B.HasEigenvalue t}
  choose g hg using fun t : S ↦ Module.End.HasEigenvalue.exists_hasEigenvector
    (show B.HasEigenvalue t.val from t.property)
  let b := Basis.span (B.eigenvectors_linearIndependent S g hg)
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (b.constr ℂ (fun _ ↦ (1 : ℂ)))
  obtain ⟨v,rfl⟩ := (Module.evalEquiv ℂ V).surjective l
  have he (t : S) : g t v = 1 := by
    have ha := DFunLike.congr_fun hl (b t)
    rw [Basis.constr_basis,LinearMap.comp_apply,Submodule.subtype_apply] at ha
    rw [show (b t).val = g t from Basis.span_apply _ t] at ha
    exact ha
  refine ⟨v,fun t f hf h0 ↦ ?_⟩
  let i : S := ⟨t,Module.End.hasEigenvalue_of_hasEigenvector hf⟩
  have hle : Submodule.span ℂ {f} ≤ B.eigenspace t :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hf.1
  have eq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [finrank_span_singleton hf.2]
    exact (dual_dimension A t).trans_le (h t))
  have hm : g i ∈ Submodule.span ℂ {f} := eq.symm ▸ (hg i).1
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
  have := he i
  rw [← ha,LinearMap.smul_apply,h0,smul_zero] at this
  exact zero_ne_one this


def Cyclic (A : Module.End ℂ V) (v : V) : Prop :=
  ∀ W : Submodule ℂ V, v ∈ W → (∀ x ∈ W, A x ∈ W) → W = ⊤

theorem cyclic (h : ∀ t, finrank ℂ (A.eigenspace t) ≤ 1) :
    ∃ v, Cyclic A v := by
  obtain ⟨v,hv⟩ := separates h
  refine ⟨v,fun W hw ha ↦ ?_⟩
  by_contra he
  let N := W.dualAnnihilator
  let B : Module.End ℂ (Dual ℂ V) := A.dualMap
  have hn : N ≠ ⊥ := fun h ↦ he (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  letI : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hn
  have hp (f : Dual ℂ V) (hf : f ∈ N) : B f ∈ N := by
    rw [show N = W.dualAnnihilator from rfl, Submodule.mem_dualAnnihilator]
    exact fun x hx ↦ (Submodule.mem_dualAnnihilator f).mp hf _ (ha x hx)
  let D : Module.End ℂ N := B.restrict hp
  obtain ⟨t,ht⟩ := D.exists_eigenvalue
  obtain ⟨f,hf⟩ := ht.exists_hasEigenvector
  have hfm : B f.val = t • f.val := congrArg Subtype.val hf.apply_eq_smul
  have hfn : f.val ≠ 0 := fun h0 ↦ hf.2 (Subtype.ext h0)
  exact hv t f.val ⟨Module.End.mem_eigenspace_iff.mpr hfm,hfn⟩
    ((Submodule.mem_dualAnnihilator f.val).mp f.property v hw)

variable {v : V}

def chain (A : Module.End ℂ V) (v : V) (i : ℕ) := (A^i) v

omit [FiniteDimensional ℂ V] in
theorem chain_next (i : ℕ) : chain A v (i+1) = A (chain A v i) := by
  rw [chain,pow_succ',Module.End.mul_apply]
  rfl

theorem Cyclic.span (h : Cyclic A v) {n : ℕ} (hn : finrank ℂ V ≤ n) :
    Submodule.span ℂ (chain A v '' Set.Iio n) = ⊤ := by
  let W := fun k : ℕ ↦ Submodule.span ℂ (chain A v '' Set.Iio k)
  have hm {i k : ℕ} (hi : i < k) : chain A v i ∈ W k :=
    Submodule.subset_span (Set.mem_image_of_mem _ hi)
  have inc (k : ℕ) : W k ≤ W (k+1) :=
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
  have step (k : ℕ) (he : W k = W (k+1)) : W k = ⊤ := by
    have hv : v ∈ W k := by
      rw [he]
      simpa only [chain,pow_zero,Module.End.one_apply] using
        (hm (i := 0) (k := k+1) (Nat.zero_lt_succ _))
    have ha : W k ≤ (W (k+1)).comap A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      change A (chain A v i) ∈ W (k+1)
      rw [← chain_next]
      exact hm (Nat.succ_lt_succ hi)
    rw [← he] at ha
    exact h _ hv (fun _ hx ↦ ha hx)
  have hr (k : ℕ) (hk : W k ≠ ⊤) : k ≤ finrank ℂ (W k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hne : W k ≠ ⊤ := fun he ↦ hk
        (top_unique (he ▸ inc k : ⊤ ≤ W (k+1)))
      have ht : finrank ℂ (W k) < finrank ℂ (W (k+1)) := lt_of_not_ge fun hg ↦
        hne (step k (Submodule.eq_of_le_of_finrank_le (inc k) hg))
      exact (ih hne).trans_lt ht
  by_contra he
  exact he (Submodule.eq_top_of_finrank_eq ((W n).finrank_le.antisymm (hn.trans (hr n he))))

end FiniteHilbert.Terminal.Cubic
