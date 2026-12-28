import FiniteHilbert.RelativeSeparation

/-! Lift a single ordering while retaining all polynomial tests on the base. -/
noncomputable section
open MvPolynomial Equiv
namespace FiniteHilbert.BinaryForms.Relative

variable {R k : Type*} [CommRing R] [Field k] {d : ℕ}
variable {Ω : Type*} {f : Ω → R →+* k} {S : Set (Ω × (Fin d → k))} {b : Ω} {x : Fin d → k}

def down (S : Set (Ω × (Fin d → k))) :=
  (fun z : Ω × (Fin d → k) ↦ (z.1,elementary z.2)) '' S

def normPoly (p : MvPolynomial (Fin d) R) : MvPolynomial (Fin d) R :=
  ∏ σ : Perm (Fin d), rename σ p

theorem norm_symmetric (p : MvPolynomial (Fin d) R) : (normPoly p).IsSymmetric := by
  intro e
  rw [normPoly,map_prod]
  simp_rw [rename_rename]
  exact Equiv.prod_comp (Equiv.mulLeft e) (fun σ : Perm (Fin d) ↦ rename σ p)

theorem lift (hb : Function.Surjective (f b)) (h : Joint f (down S) b (elementary x)) :
    ∃ σ : Perm (Fin d), Joint f S b (x ∘ σ) := by
  by_contra! he
  obtain ⟨p,hp,hn⟩ := separate hb he
  obtain ⟨q,hq⟩ := factor (k := k) (norm_symmetric p)
  have hz : eval₂Hom (f b) (elementary x) q = 0 := by
    apply h
    rintro u v ⟨⟨a,y⟩,hy,hu⟩
    change (a,elementary y) = (u,v) at hu
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hu
    rw [← hq,normPoly,map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Perm (Fin d)))
    rw [eval₂Hom_rename]
    exact hp a y hy
  rw [← hq,normPoly,map_prod] at hz
  simp only [eval₂Hom_rename,hn,Finset.prod_const_one,one_ne_zero] at hz

end FiniteHilbert.BinaryForms.Relative
