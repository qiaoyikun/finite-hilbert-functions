import FiniteHilbert.RelationForm
import FiniteHilbert.QuarticRead
import FiniteHilbert.PointProjection

/-!
# The functional and single-relation interpretations agree

In prescribed generating coordinates the quotient map on the last
power is evaluation against the single relation, times the chosen
generator of the last line.
-/

noncomputable section
open HilbertModality HilbertModality.PlaneCubic FiniteHilbert.Terminal
open FiniteHilbert.Presentation Module
namespace FiniteHilbert.TerminalQuartic.Relation

variable {A : LocalModel} {q : Q} {x y z : A.carrier}

theorem lin_pair (v : Vec 2) :
    lin H v = v 0 • truncVar H (0 : Fin 2) + v 1 • truncVar H (1 : Fin 2) := by
  conv_lhs => rw [← expand v,Fin.sum_univ_two]
  rw [map_add,map_smul,map_smul,lin_basis,lin_basis]

theorem last_map (π : Trunc H →ₐ[ℂ] A.carrier)
    (hx : π (truncVar H (0 : Fin 2)) = x) (hy : π (truncVar H (1 : Fin 2)) = y)
    (h : Values (A := A) x y z q) (w : W H) :
    π w.val = pair.flip.polar (relation q) w • z := by
  have he : π.toLinearMap.comp (W H).subtype =
      (pair.flip.polar (relation q)).smulRight z := by
    apply power_ext
    intro v
    change π (lin H v ^ 4) = _
    rw [map_pow,lin_pair,map_add,map_smul,map_smul,hx,hy,
      LinearMap.smulRight_apply,← pair.polar_symm,on_power]
    simp only [Algebra.smul_def]
    exact (h.change (v (0 : Fin 2)) (v (1 : Fin 2)) 0 0).h₀
  exact DFunLike.congr_fun he w


theorem presentation {a : Classes H} (h : Has a.out.val q) :
    ∃ b : Space H, classOf b = a ∧
      ∀ w, w ∈ plane b ↔ pair.polar w (relation q) = 0 := by
  obtain ⟨x,y,z,hg,h₀,h₁,h₂,h₃,h₄⟩ := h
  have hv : Values (A := a.out.val) x y z q := ⟨h₀,h₁,h₂,h₃,h₄⟩
  have hz := (hv.line a.out.property hg).2
  obtain ⟨b,π,hb,he,hx,hy⟩ := binary_projection (a := a) hg
  refine ⟨b,he,fun w ↦ ?_⟩
  rw [plane_mem,hb,RingHom.mem_ker,last_map π hx hy hv,pair.polar_symm,
    smul_eq_zero,or_iff_left hz]

theorem nonzero (hn : q ≠ 0) : relation q ≠ 0 := by
  obtain ⟨a,ha,_⟩ := exists_unique hn
  obtain ⟨b,_,hb⟩ := presentation ha
  intro hz
  have ht : plane b = ⊤ := top_unique fun w _ ↦
    (hb w).mpr (by rw [hz,map_zero])
  have he := pair.left.plane_dim b
  rw [ht,finrank_top,pair.left.size] at he
  exact (by decide : (1:ℕ) + 4 ≠ 4) he


theorem line {b : Space K} (hn : q ≠ 0) (hb : relation q ∈ plane b) :
    plane b = Submodule.span ℂ {relation q} := by
  have := finiteDimensional_trunc K
  symm
  apply Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb)
  rw [finrank_span_singleton (nonzero hn),pair.right.plane_dim]
  rfl

theorem principal {b : Space K} (hn : q ≠ 0) (hb : relation q ∈ plane b) :
    b.J = Ideal.span {(relation q).val} := by
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hb)
  intro t ht
  let w : W K := ⟨t,(pair.right.subspace b.mem).1 ht⟩
  have hw : w ∈ plane b := ht
  rw [line hn hb,Submodule.mem_span_singleton] at hw
  obtain ⟨c,hc⟩ := hw
  change w.val ∈ _
  rw [← hc,Submodule.coe_smul_of_tower,Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

theorem opposite_line {a : Classes H} (ha : Has a.out.val q) :
    ∃ b : Space K, classOf b = pair.dual a ∧ relation q ∈ plane b := by
  obtain ⟨b,hb,hp⟩ := presentation ha
  refine ⟨pair.opposite b,by rw [← hb,pair.dual_class],?_⟩
  rw [pair.plane_opposite,pair.mem_perp]
  exact fun z hz ↦ (hp z).mp hz

end FiniteHilbert.TerminalQuartic.Relation
