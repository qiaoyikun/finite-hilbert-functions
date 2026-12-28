import FiniteHilbert.PiecewiseRational
import FiniteHilbert.ProjectionDirection

/-!
# One rational formula outside a hypersurface

A finite Boolean test has a fixed answer wherever its nonzero
polynomials are nonvanishing. In particular a finite cover by
constructible sets over k contains a principal open set over k
in one of its members.
-/

noncomputable section
open HilbertModality MvPolynomial
namespace FiniteHilbert.Parameters

variable {ι κ J : Type} {k : Subfield ℂ} {P Q : (ι → ℂ) → Prop}
  {S : Set (ι → ℂ)}

def Generically (k : Subfield ℂ) (P : (ι → ℂ) → Prop) : Prop :=
  ∃ g : MvPolynomial ι k, g ≠ 0 ∧ ∀ x : ι → ℂ, aeval x g ≠ 0 → P x

theorem Generically.of_forall (h : ∀ x, P x) : Generically k P :=
  ⟨1,one_ne_zero,fun x _ ↦ h x⟩

theorem Generically.mono (h : Generically k P) (f : ∀ x, P x → Q x) : Generically k Q :=
  let ⟨g,hg,he⟩ := h
  ⟨g,hg,fun x hx ↦ f x (he x hx)⟩

theorem Generically.and (h : Generically k P) (g : Generically k Q) :
    Generically k (fun x ↦ P x ∧ Q x) := by
  obtain ⟨p,hp,hu⟩ := h
  obtain ⟨q,hq,hv⟩ := g
  refine ⟨_,mul_ne_zero hp hq,fun x hx ↦ ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hx
  exact ⟨hu x hx.1,hv x hx.2⟩

theorem Generically.all [Fintype J] {F : J → (ι → ℂ) → Prop}
    (h : ∀ i, Generically k (F i)) : Generically k (fun x ↦ ∀ i, F i x) := by
  choose g hg he using h
  refine ⟨∏ i, g i,Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hg i),?_⟩
  intro x hx i
  rw [map_prod,Finset.prod_ne_zero_iff] at hx
  exact he i x (hx i (Finset.mem_univ _))

theorem Generically.independent (h : Generically k P) {x : ι → ℂ}
    (hx : AlgebraicIndependent k x) : P x := by
  obtain ⟨g,hg,he⟩ := h
  exact he x fun h0 ↦ hg (hx (h0.trans (map_zero _).symm))

theorem Generically.integral [Finite ι] (h : Generically k P) :
    ∃ v : ι → ℕ, (∀ i, 0 < v i) ∧ P (fun i ↦ (v i : ℂ)) := by
  obtain ⟨g,hg,he⟩ := h
  have hn : map k.subtype g ≠ 0 :=
    fun h0 ↦ hg (map_injective _ k.subtype.injective (h0.trans (map_zero _).symm))
  obtain ⟨v,hv,hh⟩ := Projection.positive_grid hn
  rw [eval_over] at hh
  exact ⟨v,hv,he _ hh⟩

theorem DefinedOver.generic_test (h : DefinedOver k S) :
    Generically k (fun x ↦ x ∈ S) ∨ Generically k (fun x ↦ x ∉ S) := by
  induction h with
  | eqn p =>
    by_cases hp : p = 0
    · exact .inl (Generically.of_forall (fun x ↦ show aeval x p = 0 by rw [hp,map_zero]))
    exact .inr ⟨p,hp,fun _ hx ↦ hx⟩
  | univ => exact .inl (Generically.of_forall fun _ ↦ trivial)
  | inter _ _ hu hv =>
    rcases hu with hu|hu
    · rcases hv with hv|hv
      · exact .inl (hu.and hv)
      exact .inr (hv.mono fun _ h h' ↦ h h'.2)
    exact .inr (hu.mono fun _ h h' ↦ h h'.1)
  | union _ _ hu hv =>
    rcases hu with hu|hu
    · exact .inl (hu.mono fun _ h ↦ .inl h)
    rcases hv with hv|hv
    · exact .inl (hv.mono fun _ h ↦ .inr h)
    exact .inr ((hu.and hv).mono fun _ h ↦ not_or.mpr h)
  | compl _ hu =>
    exact hu.symm.imp_right fun h ↦ h.mono fun _ hx hn ↦ hn hx

theorem DefinedOver.generic_member [Finite ι] [Fintype J] {S : J → Set (ι → ℂ)}
    (h : ∀ i, DefinedOver k (S i)) (hc : ∀ x, ∃ i, x ∈ S i) :
    ∃ i, Generically k (fun x ↦ x ∈ S i) := by
  by_contra! hn
  have h' := Generically.all (fun i ↦ (h i).generic_test.resolve_left (hn i))
  obtain ⟨v,_,hv⟩ := h'.integral
  obtain ⟨i,hi⟩ := hc (fun j ↦ (v j : ℂ))
  exact hv i hi


theorem PiecewiseRational.generic [Finite ι] {f : (ι → ℂ) → κ → ℂ}
    (h : PiecewiseRational k (fun u ↦ {f u})) :
    ∃ q : Ratios k ι κ, Generically k (fun u ↦ q.Matches u (f u)) := by
  obtain ⟨n,S,g,hd,_,hr,he⟩ := h
  have hcov (x) : ∃ i, x ∈ S i := by
    obtain ⟨i,hi,_⟩ := (he x (f x)).mp rfl
    exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := DefinedOver.generic_member hd hcov
  refine ⟨g i,hi.mono fun x hx ↦ ⟨hr i x hx,?_⟩⟩
  exact (he x _).mpr ⟨i,hx,rfl⟩

end FiniteHilbert.Parameters
