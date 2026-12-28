import FiniteHilbert.TernaryVertices

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

open scoped Classical

theorem weighted (a b : ℂ) (hc : c ≠ 0) :
    Equivalent (weier a b) (weier (a*c^4) (b*c^6)) := by
  refine via (diag one_ne_zero hc (pow_ne_zero 3 hc)) (pow_ne_zero 3 hc) ?_
  intro v
  simp only [weier]
  ring

def parameter (a b : ℂ) : Option ℂ := if b = 0 then none else some (a^3/b^2)

theorem parameter_spec (t : Option ℂ) : parameter (A t) (B t) = t := by
  cases t with
  | none => simp [parameter,B]
  | some t =>
    by_cases ht : t = 0
    · simp [A,B,parameter,ht]
    simp [A,B,parameter,ht]
    field_simp; ring

theorem AB_ne (t : Option ℂ) : A t ≠ 0 ∨ B t ≠ 0 := by
  cases t with
  | none => simp [A]
  | some t => by_cases ht : t = 0 <;> simp [A,B,ht]

theorem normalize (h : a ≠ 0 ∨ b ≠ 0) :
    Equivalent (weier a b) (Vertex.regular (parameter a b)).form := by
  by_cases hb : b = 0
  · have ha := h.resolve_right (not_ne_iff.mpr hb)
    obtain ⟨r,hr,he⟩ := solvePow ha one_ne_zero (show 0 < 4 by decide)
    simpa [Vertex.form,A,B,parameter,hb,he] using weighted a b hr
  by_cases ha : a = 0
  · obtain ⟨r,hr,he⟩ := solvePow hb one_ne_zero (show 0 < 6 by decide)
    simpa [Vertex.form,A,B,parameter,hb,ha,he] using weighted a b hr
  obtain ⟨r,hr,he⟩ := solvePow hb ha (show 0 < 2 by decide)
  have ht := div_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hb)
  have he' : a*r^4 = a^3/b^2 := by rw [← he]; field_simp; ring
  have he'' : b*r^6 = a^3/b^2 := by rw [← he]; field_simp; ring
  simpa [Vertex.form,A,B,parameter,hb,ht,he',he''] using weighted a b hr

theorem weier_listed (a b : ℂ) : Listed (weier a b) := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · exact .inr ⟨_,normalize h⟩
  push_neg at h
  rw [h.1,h.2]
  exact .inr ⟨.cusp,Equivalent.refl _⟩

end FiniteHilbert.TernaryCubic

noncomputable section
namespace FiniteHilbert.TernaryCubic
open HilbertModality
open HilbertModality.Conics (V InvertibleMap gl)
open HilbertModality.PlaneCubic (cubic shear solve)

variable {a b c d e f g : ℂ}

/-- A second chart, adapted to a singular point with distinct tangents. -/
def crossing (d g : ℂ) (v : V) : ℂ := v.1*v.2.1*v.2.2 + d*v.2.1^3 + g*v.2.2^3

theorem nodeBasis : InvertibleMap (fun v : V ↦
    (3*v.2.1-3*v.2.2/4,v.2.1/2+v.2.2/24+v.1,v.2.1/2+v.2.2/24-v.1)) := by
  apply gl
  · intros; simp [Prod.ext_iff]; repeat' first | constructor | ring1
  · intros; simp [Prod.ext_iff,smul_eq_mul]; repeat' first | constructor | ring1
  · rintro ⟨x,y,z⟩ h
    simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h ⊢
    obtain ⟨u,v,w⟩ := h
    exact ⟨by linear_combination v/2-w/2,by linear_combination u/12+3*v/4+3*w/4,
      by linear_combination -u+3*v+3*w⟩

theorem node_equiv : Equivalent (crossing 1 1) node.form := by
  have h : Equivalent (crossing 1 1) (weier (-1/48) (-1/864)) := by
    apply via nodeBasis one_ne_zero
    intro v
    simp only [crossing,weier]
    ring
  apply h.trans
  have he : parameter (-1/48) (-1/864) = some (-27/4) := by norm_num [parameter]
  unfold node
  rw [← he]
  apply normalize
  left
  norm_num

theorem crossing_right (g : ℂ) : Listed (crossing 0 g) := by
  by_cases hg : g = 0
  · refine .inr ⟨.triangle,via (shear 0 0 0) one_ne_zero ?_⟩
    intro v
    simp [crossing,Vertex.form,hg]
  refine .inr ⟨.secant,via (diag hg one_ne_zero one_ne_zero) hg ?_⟩
  intro v
  simp only [crossing,Vertex.form]
  ring

theorem crossing_listed (d g : ℂ) : Listed (crossing d g) := by
  by_cases hd : d = 0
  · exact hd ▸ crossing_right g
  by_cases hg : g = 0
  · refine move swapYZ ?_ (crossing_right d)
    intros
    simp only [crossing,hg]
    ring
  obtain ⟨s,hs,he⟩ := solvePow hd hg (show 0 < 3 by decide)
  obtain ⟨t,hf⟩ := solve hs g
  have ht : t ≠ 0 := by intro hz; simp [hz] at hf; exact hg hf
  refine .inr ⟨node,Equivalent.trans (via (diag ht hs one_ne_zero) hg ?_) node_equiv⟩
  rintro ⟨x,y,z⟩
  simp only [crossing]
  linear_combination y^3*he - x*y*z*hf

end FiniteHilbert.TernaryCubic
