import FiniteHilbert.CubicValues
import FiniteHilbert.Realization

/-! F5 is a chain with three elements, including the one-layer endpoint. -/

noncomputable section
open HilbertModality HilbertModality.Binary Module
namespace FiniteHilbert.ScalarTail.Three

variable {s m : ℕ} {β γ : Law m} {g : Vec m ≃ₗ[ℂ] Vec m}

theorem map_tri (h : ∀ u v, g (β u v) = γ (g u) (g v)) (u v w : Vec m) :
    g (tri β u v w) = tri γ (g u) (g v) (g w) := by rw [tri,tri,h,h]

/-- In the pure cube, u²v ≠ 0 implies uv² ≠ 0. -/
theorem pure (B : BasisAt 0) : table B 1 ∉ lawOrbit (table B 0) := by
  rintro ⟨g,hg⟩
  obtain ⟨u,hu⟩ := g.surjective (P B 1)
  obtain ⟨v,hv⟩ := g.surjective (Y B)
  obtain ⟨a,b,hu'⟩ := front_decomp B u
  obtain ⟨p,q,hv'⟩ := front_decomp B v
  have h := map_tri hg u v v
  have h' := map_tri hg u u v
  unfold table at h h'
  have he := P_ne B (by decide)
  rw [hu,hv,v011 B _ le_rfl,evaluation _ _ hu' hv' hv'] at h
  rw [hu,hv,v001 B _ le_rfl,evaluation _ _ hu' hu' hv'] at h'
  simp [rep,cubic,map_smul,smul_eq_zero,he,show g (P B 3) ≠ 0 from
    fun h ↦ he (g.injective (h.trans (map_zero g).symm))] at h
  rcases h with h|h <;> simp [rep,cubic,h,Ne.symm he] at h'

/-- The squarefree cubic has no nonzero linear direction v with v²m = 0. -/
theorem squarefree (B : BasisAt 0) : table B 1 ∉ lawOrbit (table B 2) := by
  rintro ⟨g,hg⟩
  obtain ⟨u,hu⟩ := g.surjective (P B 1)
  obtain ⟨v,hv⟩ := g.surjective (Y B)
  obtain ⟨a,b,hu'⟩ := front_decomp B u
  obtain ⟨p,q,hv'⟩ := front_decomp B v
  have ha (w) : tri (table B 2) v v w = 0 := by
    apply g.injective
    rw [map_tri hg,hv,map_zero]
    obtain ⟨r,t,ht⟩ := front_decomp B (g w)
    have hy : front B (Y B) = (0 : ℂ) • P B 1 + (1 : ℂ) • Y B := by
      rw [Y,W_mixed B 0 (by decide) (by decide),front_basis,xp_mixed,yp_mixed]
      simp
    rw [table,evaluation _ _ hy hy ht]
    simp [rep,cubic]
  have hX : front B (P B 1) = (1 : ℂ) • P B 1 + (0 : ℂ) • Y B := by
    simp [P,front_basis,xp,yp]
  have hY : front B (Y B) = (0 : ℂ) • P B 1 + (1 : ℂ) • Y B := by
    rw [Y,W_mixed B 0 (by decide) (by decide),front_basis,xp_mixed,yp_mixed]
    simp
  have he := P_ne B (by decide)
  have h1 := ha (P B 1)
  have h2 := ha (Y B)
  rw [table,evaluation _ _ hv' hv' hX] at h1
  rw [table,evaluation _ _ hv' hv' hY] at h2
  simp [rep,cubic,smul_eq_zero,he] at h1 h2
  have hpq : p = 0 ∧ q = 0 := by
    have hm : p*q = 0 := by linear_combination h2/2
    rcases mul_eq_zero.mp hm with hp | hq
    · simp [hp] at h1; exact ⟨hp,h1⟩
    simp [hq] at h1; exact ⟨h1,hq⟩
  have h' := map_tri hg u u v
  rw [hu,hv,table,table,v001 B _ le_rfl,evaluation _ _ hu' hu' hv'] at h'
  simp [rep,cubic,hpq.1,hpq.2,Ne.symm he] at h'

theorem tail_low (B : BasisAt (s+1)) : table B 1 ∉ lawOrbit (table B 0) := by
  rintro ⟨g,hg⟩
  obtain ⟨F,_,hf,h⟩ := lift B (rep (s+1) 0) (rep (s+1) 1) (by decide) (by omega)
  obtain ⟨v,hv,hv'⟩ := h _ g hg
  obtain ⟨w,hw⟩ := g.surjective (P B 1)
  obtain ⟨r,a,b,hh⟩ := mixed B (rep (s+1) 0) (by omega) hv w
  have he := map_tri hg v v w
  unfold table at he hv'
  rw [hv',hf,hw,hh,v110 B _ (by omega)] at he
  simp [rep,cubic,Ne.symm (P_ne B (by omega))] at he

theorem tail_high (B : BasisAt (s+1)) : table B 2 ∉ lawOrbit (table B 1) := by
  rintro ⟨g,hg⟩
  obtain ⟨F,_,hf,h⟩ := lift B (rep (s+1) 1) (rep (s+1) 2) (by decide) (by omega)
  obtain ⟨v,hv,hv'⟩ := h _ g hg
  obtain ⟨r,hh⟩ := cube B (rep (s+1) 1) (by omega) hv
  have he := map_tri hg v v v
  unfold table at he hv'
  rw [hv',hf,hh,v111 B _ (by omega)] at he
  simp [rep,cubic,Ne.symm (P_ne B (by omega))] at he

theorem criterion (B : BasisAt s) (i j : Fin 3) :
    Degenerates (table B i) (table B j) ↔ j ≤ i := by
  obtain ⟨h,k⟩ := edges B
  have hl : ¬ Degenerates (table B 0) (table B 1) := by
    intro h'
    have he := h'.antisymm k
    cases s with
    | zero => exact pure B he
    | succ s => exact tail_low B he
  have hh : ¬ Degenerates (table B 1) (table B 2) := by
    intro h'
    have he := h'.antisymm h
    cases s with
    | zero => exact squarefree B (lawOrbit_symm he)
    | succ s => exact tail_high B he
  have ht : ¬ Degenerates (table B 0) (table B 2) := fun ht ↦ hl (ht.trans h)
  have hd := h.trans k
  fin_cases i <;> fin_cases j <;> simp [h,k,hl,hh,ht,hd,Degenerates.refl]

def diagram (s : ℕ) : Fin 3 ≃o Classes (Cubic.F s) :=
  let B := (family3 s).frame.some
  labelIso (fun i ↦ ⟨table B i,(family3 s).mem B _⟩) (fun β ↦ cover B _ β.property)
    (criterion B)

end FiniteHilbert.ScalarTail.Three
