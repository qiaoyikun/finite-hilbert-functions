import FiniteHilbert.RootCorrespondence

/-!
# Reconstructing the ordered image from two triples
-/

namespace FiniteHilbert.BinaryForms

variable {d : ℕ} {K : Type*} [Field K] {u v : Fin d → K}

def recover (p q : K × K × K) (t : K) : K :=
  let (a,b,c) := p
  let (x,y,z) := q
  let U := num a b c t * (z-y)
  let V := num b a c t * (z-x)
  (x*U - y*V) / (U-V)

theorem recover_eq {a b c t x y z s : K} (h : Triple a b c) (h' : Triple x y z)
    (he : Cross a b c t x y z s) : recover (a,b,c) (x,y,z) t = s := by
  let U := num a b c t * (z-y)
  let V := num b a c t * (z-x)
  have hn : x*U - y*V = s*(U-V) := by
    unfold U V
    unfold Cross num at he
    unfold num
    linear_combination -he
  apply (div_eq_iff ?_).mpr hn
  change U - V ≠ 0
  intro hv
  have hz : (x-y)*U = 0 := by
    rw [sub_mul,sub_eq_zero.mp hv]
    rwa [hv,mul_zero,sub_eq_zero.mp hv] at hn
  have hU := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h'.1)
  have hV := (sub_eq_zero.mp hv).symm.trans hU
  simp [U,num,sub_eq_zero,h.2.1.symm,h'.2.2.symm] at hU
  simp [V,num,sub_eq_zero,h.2.2.symm,h'.2.1.symm] at hV
  exact h.1 (hV.symm.trans hU)

theorem recover_identification (ι : K →+* ℂ) {w : Fin d → K} {i j l}
    (hu : Triple (u i) (u j) (u l)) (hw : w ∈ identifications ι u v) :
    recover (atThree u i j l) (atThree w i j l) ∘ u = w := by
  have h := (lift_test ι _ _).mp hw.1
  exact funext fun r ↦ recover_eq hu (h.1.triple hu) (h.2 i j l r)

variable [DecidableEq K]

def recoverAll (u v : Fin d → K) (p : K × K × K) : Finset (Fin d → K) :=
  (hits u v p).image fun q ↦ recover p q ∘ u

theorem recoverAll_eq (ι : K →+* ℂ) {p} (hp : p ∈ frames (points u)) :
    (recoverAll u v p : Set (Fin d → K)) = identifications ι u v := by
  obtain ⟨i,j,l,rfl⟩ := indices hp
  have ht := (at_mem _ _ _ _).mp hp
  ext w
  rw [Finset.mem_coe,recoverAll,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨t,ht',rfl⟩ := (mem_hits ι ht v q).mp hq
    rwa [recover_identification ι ht ht']
  intro hw
  exact ⟨_,(mem_hits ι ht v _).mpr ⟨w,hw,rfl⟩,recover_identification ι ht hw⟩

end FiniteHilbert.BinaryForms
