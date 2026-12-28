import FiniteHilbert.KernelDimensionLift
import FiniteHilbert.PolynomialLinear

/-! A finite subfamily suffices to move vectors satisfying arbitrary linear conditions. -/
noncomputable section
open HilbertModality Module LinearMap
namespace FiniteHilbert.Segre.Kronecker

variable {Ω ι κ U V : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup V] [Module ℂ V] {a : Ω → ι → ℂ} {d : ℕ}

theorem finite_tests (F : κ → Dual ℂ U) :
    ∃ s : Finset κ, ∀ v, (∀ i ∈ s, F i v = 0) ↔ ∀ i, F i v = 0 := by
  classical
  let E := fun s : Finset κ ↦ ker (LinearMap.pi fun i : s ↦ F i)
  have hm (s : Finset κ) (v : U) : v ∈ E s ↔ ∀ i ∈ s, F i v = 0 := by
    simp only [E,mem_ker,funext_iff,pi_apply,Pi.zero_apply,Subtype.forall]
  have h : ∃ n, ∃ s, finrank ℂ (E s) = n := ⟨_,∅,rfl⟩
  obtain ⟨s,hs⟩ := Nat.find_spec h
  refine ⟨s,fun v ↦ ⟨fun hv i ↦ ?_,fun hv i _ ↦ hv i⟩⟩
  have hl : E (insert i s) ≤ E s := fun w hw ↦ (hm _ _).mpr fun j hj ↦
    (hm _ _).mp hw j (Finset.mem_insert_of_mem hj)
  have he := Submodule.eq_of_le_of_finrank_le hl
    (hs.le.trans (Nat.find_min' h ⟨insert i s,rfl⟩))
  exact (hm _ _).mp (he.symm ▸ (hm s v).mpr hv : v ∈ E (insert i s)) i
    (Finset.mem_insert_self _ _)

theorem move_tests (F : Ω → κ → Dual ℂ U)
    (hf : ∀ i v, PolyOn a (fun z ↦ F z i v)) (c : Ω) (K : Submodule ℂ U)
    (hc : ∀ v, v ∈ K ↔ ∀ i, F c i v = 0) :
    ∃ Q : Ω → U → U, (∀ v (l : Dual ℂ U), PolyOn a (fun z ↦ l (Q z v))) ∧
      (∀ v ∈ K, Q c v = v) ∧
      ∀ z (W : Submodule ℂ U), (∀ v ∈ W, ∀ i, F z i v = 0) → finrank ℂ K ≤ finrank ℂ W →
        ∀ v, Q z v ∈ W := by
  obtain ⟨s,hs⟩ := finite_tests (F c)
  let G := fun z ↦ LinearMap.pi fun i : s ↦ F z i
  have he : ker (G c) = K := by
    ext v
    simp only [G,mem_ker,funext_iff,pi_apply,Pi.zero_apply,Subtype.forall,hc,hs]
  obtain ⟨Q,hQ,h0,h⟩ := move_kernel_bound (a := a) G
    (fun v l ↦ polynomial_linear (y := fun z ↦ G z v) (fun i ↦ hf i v) l) c
  rw [he] at h0 h
  exact ⟨Q,hQ,h0,fun z W hw ↦ h z W (fun v hv ↦ mem_ker.mpr (funext fun i ↦ hw v hv i))⟩

end FiniteHilbert.Segre.Kronecker
