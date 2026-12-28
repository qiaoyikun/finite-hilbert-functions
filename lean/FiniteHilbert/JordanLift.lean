import FiniteHilbert.JordanFamily
import FiniteHilbert.JordanComplement
import FiniteHilbert.UnmovedKernel

/-!
# Lifting generators from a shifted image
-/
noncomputable section
open Module FiniteHilbert.Coordinates
namespace FiniteHilbert.Terminal.Quadrics.Strings

open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {A : Module.End ℂ V} {U : Submodule ℂ V} {a b : ℂ}

omit [FiniteDimensional ℂ V] in
theorem retained (h : Stable A U) (hne : b ≠ a) {x : V} (hx : x ∈ U)
    {m : ℕ} (hk : ((factor A b)^m) x = 0) : x ∈ U.map (factor A a) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at hk
    rw [hk]
    exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply] at hk
    have he := ih (h.shift b ⟨x,hx,rfl⟩) hk
    have hf : factor A a x ∈ U.map (factor A a) := ⟨x,hx,rfl⟩
    apply ((U.map (factor A a)).smul_mem_iff (sub_ne_zero.mpr hne)).mp
    rw [show (b-a) • x = factor A a x - factor A b x by
      rw [factor_apply,factor_apply,sub_smul]; abel]
    exact Submodule.sub_mem _ hf he

def extendBlock (a : ℂ) (x : Block) : Block :=
  ⟨x.root,if x.root = a then x.len+1 else x.len⟩

theorem trim_extend (a : ℂ) (x : Block) : trim a (extendBlock a x) = x := by
  cases x with
  | mk b l =>
    by_cases e : b = a <;> simp [trim,extendBlock,e]

variable {h : Stable A U}

omit [FiniteDimensional ℂ V] in
theorem lift_generator (G : Family (h.shifted a)) (i : G.I) :
    ∃ x ∈ U, ((factor A (extendBlock a (G.block i)).root) ^
      (extendBlock a (G.block i)).len) x = 0 ∧
      ∀ R : Submodule ℂ V, Stable A R → x ∈ R → G.gen i ∈ R ∧
        G.gen i ∈ R.map (factor A a) := by
  by_cases e : (G.block i).root = a
  · obtain ⟨x,hx,he⟩ := G.mem i
    refine ⟨x,hx,?_,fun R hr hy ↦
      ⟨hr.shift a ⟨x,hy,he⟩,⟨x,hy,he⟩⟩⟩
    have hu := G.killed i
    rw [e] at hu
    simp only [extendBlock,e,if_true,pow_succ,Module.End.mul_apply,he,hu]
  refine ⟨G.gen i,h.shift a (G.mem i),?_,fun R hr hy ↦
    ⟨hy,retained hr e hy (G.killed i)⟩⟩
  simpa only [extendBlock,e,if_false] using G.killed i

omit [FiniteDimensional ℂ V] in
theorem lifted_span (G : Family (h.shifted a)) (R : Submodule ℂ V) (hr : Stable A R)
    (he : ∀ i, G.gen i ∈ R ⊓ U ∧ G.gen i ∈ (R ⊓ U).map (factor A a))
    (hk : U.map (factor A a) ≤ R → U ⊓ LinearMap.ker (factor A a) ≤ R) : U ≤ R := by
  have hp : Stable A (R ⊓ U) := fun x hx ↦ ⟨hr x hx.1,h x hx.2⟩
  have hm := G.spans _ (hp.shifted a) (fun i ↦ (he i).2)
  have hl := hk (G.spans _ hr (fun i ↦ (he i).1.1))
  intro x hx
  obtain ⟨y,hy,heq⟩ := hm (show factor A a x ∈ U.map (factor A a) from ⟨x,hx,rfl⟩)
  have hz : x-y ∈ LinearMap.ker (factor A a) := by
    rw [LinearMap.mem_ker,map_sub,heq,sub_self]
  have hw := hl (show x-y ∈ U ⊓ LinearMap.ker (factor A a) from ⟨U.sub_mem hx hy.2,hz⟩)
  exact (R.sub_mem_iff_left hy.1).mp hw

theorem lifted_counts (G : Family (h.shifted a)) (b : ℂ) :
    ∑ i : G.I ⊕ Fin (newCount h a),
      hits b (Sum.elim (fun j ↦ extendBlock a (G.block j)) (fun _ ↦ ⟨a,1⟩) i) =
      nullity (factor (part h) b) := by
  have he : ∀ i, hits b (extendBlock a (G.block i)) = hits b (G.block i) := by
    intro i
    by_cases e : (G.block i).root = a <;> simp [hits,extendBlock,e,G.pos]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,he,G.number,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  by_cases hb : b = a
  · subst b
    simpa [hits] using count_add h a
  simp [hits,Ne.symm hb,nullity_retained h hb]

theorem extend (G : Family (h.shifted a)) :
    ∃ F : Family h, Tracks F a G := by
  choose x hx hk hr using lift_generator (h := h) G
  obtain ⟨v,hv,hw⟩ := new_generators h a
  let L : G.I ⊕ Fin (newCount h a) → Block :=
    Sum.elim (fun i ↦ extendBlock a (G.block i)) (fun _ ↦ ⟨a,1⟩)
  let y := Sum.elim x v
  have hp : ∀ i, 0 < (L i).len := by
    rintro (i|i)
    · by_cases e : (G.block i).root = a <;> simp [L,extendBlock,e,G.pos]
    exact Nat.one_pos
  have hm : ∀ i, y i ∈ U := by
    rintro (i|i)
    · exact hx i
    exact (hv i).1
  have ht : ∀ i, ((factor A (L i).root) ^ (L i).len) (y i) = 0 := by
    rintro (i|i)
    · exact hk i
    simpa [L,y] using LinearMap.mem_ker.mp (hv i).2
  have hs : ∀ R : Submodule ℂ V, Stable A R → (∀ i, y i ∈ R) → U ≤ R := by
    intro R hR hgen
    have hu : Stable A (R ⊓ U) := fun x hx ↦ ⟨hR x hx.1,h x hx.2⟩
    exact lifted_span (h := h) G R hR (fun i ↦ hr i _ hu ⟨hgen (.inl i),hx i⟩)
      (fun he ↦ hw R he (fun i ↦ hgen (.inr i)))
  let F : Family h := ⟨G.I ⊕ Fin (newCount h a),L,y,hp,hm,ht,hs,lifted_counts (h := h) G⟩
  refine ⟨F,fun w hw' ↦ ?_⟩
  change ∑ i, w (trim a (L i)) = _
  rw [Fintype.sum_sum_type]
  have he : w (trim a ⟨a,1⟩) = 0 := hw' _ (by simp [trim])
  simp [L,trim_extend,he]

end FiniteHilbert.Terminal.Quadrics.Strings
