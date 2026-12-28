import FiniteHilbert.ShiftedObstruction
import FiniteHilbert.MonomialRealization

/-!
# Distinct shifted diagrams cannot give bases for one another

An invertible transition matrix taking the marked basis of T to
a word basis of U must also be invertible on each associated graded
piece. The polynomial from the opposite flags rules this out as soon
as T contains a monomial absent from U.
-/

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Monomial.Table

variable {n d e : ℕ} {β γ : Law d} (T : Table n e β) (U : Table n e γ)
    {g : Poly n →ₐ[ℂ] Poly n} {p : Poly n} {t : ℕ} {H : HF}

def select : Poly n →ₗ[ℂ] Vec d :=
  LinearMap.pi fun i ↦ MvPolynomial.lcoeff ℂ (T.label i).toFinsupp

@[simp] theorem select_mon (w : Word n) : T.select (mon w) = T.mark w :=
  T.coordinates_mon w

theorem select_high (h : Supported p (fun u ↦ u ∈ T.diagram → t < u.card)) :
    T.select p ∈ T.high t := by
  rw [T.high_iff]
  intro i hi
  exact by_contra fun hc ↦ hi.not_gt (h.coeff hc (T.label_mem i))

theorem select_not_high (hp : p ≠ 0) (ht : 0 < t)
    (h : Supported p (fun u ↦ u ∈ T.diagram ∧ u.card = t)) :
    T.select p ∉ T.high t := by
  intro he
  obtain ⟨m,hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hp)
  obtain ⟨hw,hc⟩ := h m hm
  rcases (T.mem_diagram _).mp hw with hz|⟨i,hi⟩
  · rw [hz,Multiset.card_zero] at hc
    omega
  have hh : MvPolynomial.coeff (T.label i).toFinsupp p = 0 :=
    T.high_iff.mp he i (by rw [hi,hc])
  rw [hi,Finsupp.toMultiset_toFinsupp] at hh
  exact MvPolynomial.mem_support_iff.mp hm hh

def transition (g : Poly n →ₐ[ℂ] Poly n) : Vec d →ₗ[ℂ] Vec d :=
  (Pi.basisFun ℂ (Fin d)).constr ℂ (fun i ↦ U.select (g (mon (T.label i))))

theorem transition_apply (g : Poly n →ₐ[ℂ] Poly n) (i : Fin d) :
    T.transition U g (basisVector i) = U.select (g (mon (T.label i))) := by
  have he : Pi.basisFun ℂ (Fin d) i = basisVector i := Pi.basisFun_apply _ _ _
  rw [transition,← he,Basis.constr_basis]

theorem transition_high (hg : Positive g) (t : ℕ) :
    (T.high t).map (T.transition U g) ≤ U.high t := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,(hi : t ≤ (T.label i).card-1),rfl⟩
  rw [show Pi.basisFun ℂ (Fin d) i = basisVector i from Pi.basisFun_apply _ _ _]
  change T.transition U g (basisVector i) ∈ U.high t
  rw [T.transition_apply]
  have := T.pos i
  exact U.select_high ((hg.degree _).mono fun _ h _ ↦ by omega)

theorem transition_poly (g : Poly n →ₐ[ℂ] Poly n)
    (h : Supported p (fun u ↦ u ∈ T.diagram ∧ 0 < u.card)) :
    T.transition U g (T.select p) = U.select (g p) := by
  rw [p.as_sum,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  obtain ⟨hw,hc⟩ := h m hm
  rcases (T.mem_diagram _).mp hw with hz|⟨i,hi⟩
  · exact (Multiset.card_pos.mp hc hz).elim
  rw [term,map_smul,map_smul,map_smul,map_smul,← hi,T.select_mon,T.mark_label,
    T.transition_apply]

theorem reflects_high (ht : Diagram H T.diagram) (hu : Diagram H U.diagram)
    (hg : Positive g) (hf : Function.Bijective (T.transition U g)) {v : Vec d}
    (hv : T.transition U g v ∈ U.high t) : v ∈ T.high t := by
  have he : (T.high t).map (T.transition U g) = U.high t := by
    apply Submodule.eq_of_le_of_finrank_eq (T.transition_high U hg _)
    exact ((LinearEquiv.ofBijective _ hf).finrank_map_eq (T.high t)).trans (by
      rw [T.high_card,U.high_card,ht.tail,hu.tail])
  rw [← he] at hv
  obtain ⟨x,hx,he⟩ := hv
  exact hf.1 he ▸ hx

/-- In particular two different shifted sets cannot pass the same
word basis test in either direction. -/
theorem shifted_unique (ht : Diagram H T.diagram) (hu : Diagram H U.diagram)
    (hs : Shifted T.diagram) (hs' : Shifted U.diagram) (hg : Positive g)
    (hf : Function.Bijective (T.transition U g)) : T.diagram = U.diagram := by
  apply Finset.eq_of_subset_of_card_le _ (by
    have ht' := ht.tail 0
    have hu' := hu.tail 0
    simp at ht' hu'
    exact (hu'.trans ht'.symm).le)
  intro w hw
  by_contra he
  have hw' := Multiset.card_pos.mpr (show w ≠ 0 from fun hz ↦ he (hz ▸ U.zero_mem))
  obtain ⟨p,hp,hD,hE⟩ := Flags.obstruction hs hs' hg hw he
  apply T.select_not_high hp hw' hD
  apply T.reflects_high U ht hu hg hf
  rw [T.transition_poly U g (hD.mono fun _ h ↦ ⟨h.1,hw'.trans_eq h.2.symm⟩)]
  exact U.select_high hE

end FiniteHilbert.Monomial.Table
