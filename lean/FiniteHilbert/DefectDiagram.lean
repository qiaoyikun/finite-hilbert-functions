import FiniteHilbert.DefectIntrinsic
import FiniteHilbert.DefectArcs
import FiniteHilbert.ChainCriterion

/-! The lifted quadratic equation gives seven distinct orbits, totally ordered. -/

noncomputable section
open HilbertModality HilbertModality.Ternary Module
namespace FiniteHilbert.Eleven

variable {G : V →ₗ[ℂ] V} {a : ℂ} (B : Frame)

theorem double_not_simple {p q r s : ℂ} (ha : a ≠ 0)
    (h : ∀ u v : ℂ, 3*(u*p+v*q)*(u*r+v*s)^2 = a*(u^3+3*u*v^2)) : False := by
  have hx := h 1 0
  have hy := h 0 1
  have hp := h 1 1
  have hm := h 1 (-1)
  norm_num at hx hy hp hm
  have hs : s = 0 := by
    by_contra hs
    have hq : q = 0 := by simpa [hs] using hy
    rw [hq] at hp hm
    have hz : 12*p*r*s = 0 := by linear_combination hp - hm
    have he : p = 0 ∨ r = 0 := by simpa [hs] using hz
    rcases he with rfl|rfl <;> simp_all
  rw [hs] at hp hm
  apply ha
  linear_combination (2*hx-hp-hm)/6

theorem binary {C D} (h : Equivalent C D G a) (hi : D.i = 0) (hj : D.j = 0) (u v : ℂ) :
    cubic C (u • G Y + v • G Z) = a*cubic D (0,u,v) := by
  have hw : u • Y + v • Z = (0,u,v) := by simp [Y,Z,Prod.smul_mk]
  rw [← map_smul,← map_smul,← map_add,hw]
  exact h.c (by simp [Radical,hi,hj])

theorem no_simple (h : Equivalent (rep 2) (rep 3) G a) : False := by
  apply double_not_simple (p := (G Y).2.1) (q := (G Z).2.1) (r := (G Y).2.2)
    (s := (G Z).2.2) h.nz
  intro u v
  have e (w : V) (s : ℂ) : s • w = (s*w.1,s*w.2.1,s*w.2.2) := rfl
  simpa [rep,cubic,e] using binary h rfl rfl u v

theorem no_double (h : Equivalent (rep 1) (rep 2) G a) : False := by
  have hy := h.c (w := Y) (by simp [rep,Y,Radical])
  have hz := h.c (w := Z) (by simp [rep,Z,Radical])
  have hp := h.c (w := Y+Z) (by simp [rep,Y,Z,Radical])
  rw [map_add] at hp
  simp [cubic,rep,Y,Z] at hy hz
  simp [cubic,rep,Y,Z,hy,hz,h.nz] at hp

theorem rank_one (h : Equivalent (rep 3) (rep 4) G a) : False := by
  have hx := h.q X
  have hy := h.q Y
  have hp := h.q (X+Y)
  rw [map_add] at hp
  norm_num [quad,rep,X,Y] at hx hy hp
  have hn : (G (1,0,0)).1 * (G (0,1,0)).1 = 0 := by linear_combination (hp-hx-hy)/2
  rcases mul_eq_zero.mp hn with h0|h0
  · exact h.nz (by simpa [h0] using hx.symm)
  exact h.nz (by simpa [h0] using hy.symm)

theorem rank_three (h : Equivalent (rep 6) (rep 5) G a) : False := by
  have hz := h.rad (w := Z) (by simp [Radical,rep,Z])
  simp [Radical,rep] at hz
  have h0 : G Z = 0 := Prod.ext hz.1 (Prod.ext hz.2.1 hz.2.2)
  have he := LinearMap.injective_iff_surjective.mpr h.onto
  have hn : Z = 0 := he (h0.trans (map_zero G).symm)
  simp [Z] at hn

theorem strict (i j : Fin 7) (h : i.val = j.val+1) : table B i ∉ lawOrbit (table B j) := by
  intro ho
  have hc : ∀ i j : Fin 7, i.val = j.val+1 →
      i = 1 ∧ j = 0 ∨ i = 2 ∧ j = 1 ∨ i = 3 ∧ j = 2 ∨
      i = 4 ∧ j = 3 ∨ i = 5 ∧ j = 4 ∨ i = 6 ∧ j = 5 := by decide
  obtain ⟨G,a,he⟩ := equivalent B ho
  rcases hc i j h with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have hh := he.c (w := Y) (by simp [Radical,rep,Y])
    simp [rep,cubic,Y] at hh
    exact he.nz hh.symm
  · exact no_double he
  · exact no_simple he
  · exact rank_one he
  · have hh := he.c (w := Z) (by simp [Radical,rep,Z])
    simp [rep,cubic,Z] at hh
    exact he.nz hh.symm
  obtain ⟨_,_,he'⟩ := equivalent B (lawOrbit_symm ho)
  exact rank_three he'

def diagram : Fin 7 ≃o Classes H :=
  chainIso (table B) (fun _ ↦ mem B _) (cover B) (step B) (strict B)

end FiniteHilbert.Eleven
