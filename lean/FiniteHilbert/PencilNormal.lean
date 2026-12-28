import FiniteHilbert.PencilRoot

/-!
# Exhaustion of the signed quartics by the proposed vertices
-/
noncomputable section
open HilbertModality
open FiniteHilbert.TerminalQuartic (Q)
namespace FiniteHilbert.BinaryPencil

open scoped Classical

variable {p q : Point} {a b c d e k r s t u l : ℂ}

open Vertex

theorem null_last (hp : Point.valid ⟨⟨a,b,0,0,0⟩,k⟩) :
    Listed ⟨⟨a,b,0,0,0⟩,k⟩ := by
  have hk : k = 0 := by simpa [Q.I] using hp.2.symm
  subst k
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by
      rintro rfl
      exact hp.1 rfl
    refine ⟨Vertex.pure,?_⟩
    convert Moves.stretch (Point.mk ⟨a,0,0,0,0⟩ 0) one_ne_zero (inv_ne_zero ha) using 1
    ext <;> simp [point,Point.stretch,ha]
  let s := -a/(4*b)
  have ha : a+4*s*b = 0 := by unfold s; field_simp; ring
  refine ⟨triple,(Moves.shear _ s).trans ((Moves.swap _).trans ?_)⟩
  convert Moves.stretch (Point.mk ⟨0,0,0,b,0⟩ 0) one_ne_zero (inv_ne_zero hb) using 1
  · ext <;> simp [Point.swap,Point.shear,Q.swap,Q.shear,ha]
  ext <;> simp [point,Point.stretch,hb]

theorem signed_double (hk : k ≠ 0) (h : c^2 = k^2) :
    Listed ⟨⟨0,0,c,0,0⟩,k⟩ := by
  have hm := Moves.stretch (Point.mk ⟨0,0,c,0,0⟩ k) one_ne_zero (inv_ne_zero hk)
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ h with e|e
  · refine ⟨plus,?_⟩
    convert hm using 1
    ext <;> simp [point,Point.stretch,e,hk]
  refine ⟨minus,?_⟩
  convert hm using 1
  ext <;> simp [point,Point.stretch,e,hk]

theorem other_root (hc : c ≠ 0) (ha : a ≠ 0) (hp : Point.valid ⟨⟨a,0,c,0,0⟩,k⟩) :
    Listed ⟨⟨a,0,c,0,0⟩,k⟩ := by
  have hn : 6*c ≠ 0 := mul_ne_zero (by norm_num) hc
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-a/(6*c)) (by decide : 0 < 2)
  have he : a+6*s^2*c = 0 := by
    rw [hs]
    field_simp
    ring
  have hu : s ≠ 0 := fun h ↦ ha (by simpa [h] using he)
  let p : Point := ⟨⟨a,0,c,0,0⟩,k⟩
  have hm : Moves p ⟨⟨0,0,c,3*s*c,0⟩,k⟩ := by
    convert (Moves.shear p s).trans (.swap _) using 1
    ext <;> simp [p,Point.shear,Point.swap,Q.shear,Q.swap,he]
  exact hm.pull (simple (hm.valid hp) (by simp [hu,hc]))

theorem multiple (hp : Point.valid ⟨⟨a,b,c,0,0⟩,k⟩) :
    Listed ⟨⟨a,b,c,0,0⟩,k⟩ := by
  by_cases hc : c = 0
  · subst c
    exact null_last hp
  let p : Point := ⟨⟨a,b,c,0,0⟩,k⟩
  let s := -b/(3*c)
  have he : b+3*s*c = 0 := by unfold s; field_simp; ring
  let z := (p.shear s).form.a
  have hm : Moves p ⟨⟨z,0,c,0,0⟩,k⟩ := by
    convert Moves.shear p s using 1
    ext <;> simp [z,p,Point.shear,Q.shear,he]
  apply hm.pull
  by_cases hz : z = 0
  · rw [hz]
    have ht : c^2 = k^2 := by simpa [Q.I] using hp.2
    have hk : k ≠ 0 := fun h ↦ hc (by simpa [h] using ht)
    exact signed_double hk ht
  exact other_root hc hz (hm.valid hp)

theorem normalize (hp : p.valid) : Listed p := by
  obtain ⟨a,b,c,d,hm⟩ := with_root p
  apply hm.pull
  by_cases hd : d = 0
  · subst d
    exact multiple (hm.valid hp)
  exact simple (hm.valid hp) hd

end FiniteHilbert.BinaryPencil
