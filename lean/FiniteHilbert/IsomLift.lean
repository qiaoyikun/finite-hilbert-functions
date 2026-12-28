import FiniteHilbert.IsomVariation

/-!
# All first-order lifts of an isomorphism

In pair coordinates on the dual numbers a complex-linear map is
linear over the dual numbers exactly when it commutes with ε.
The product on pairs is the scalar extension of the original law.
-/

noncomputable section
open HilbertModality FiniteHilbert.OrbitParam
namespace FiniteHilbert.LawIsom

variable {d : ℕ} {b c : Law d} {x : Entries d}

abbrev Thick (d : ℕ) := Vec d × Vec d
abbrev ThickEnd (d : ℕ) := Thick d →ₗ[ℂ] Thick d

def eps (u : Thick d) : Thick d := (0,u.1)

def product (b : Law d) (u v : Thick d) : Thick d :=
  (b u.1 v.1, b u.2 v.1 + b u.1 v.2)

def Lifts (x : Entries d) (F : ThickEnd d) : Prop :=
  (∀ u, (F u).1 = lin x u.1) ∧ ∀ u, F (eps u) = eps (F u)

def lift (x : Entries d) (D : Endom d) : ThickEnd d where
  toFun u := (lin x u.1,D u.1 + lin x u.2)
  map_add' u v := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]; congr 1; abel
  map_smul' a u := by simp [smul_add]

theorem lift_spec (x : Entries d) (D : Endom d) : Lifts x (lift x D) :=
  ⟨fun _ ↦ rfl, fun u ↦ by change (lin x 0,D 0 + lin x u.1) = (0,lin x u.1); simp⟩

def coeff (F : ThickEnd d) : Endom d :=
  (LinearMap.snd ℂ _ _).comp (F.comp (LinearMap.inl ℂ _ _))

@[simp] theorem coeff_lift (x : Entries d) (D : Endom d) : coeff (lift x D) = D := by
  apply LinearMap.ext
  intro u
  change D u + lin x 0 = D u
  simp

theorem Lifts.unique {F : ThickEnd d} (h : Lifts x F) : F = lift x (coeff F) := by
  apply LinearMap.ext
  rintro ⟨u,v⟩
  refine Prod.ext (h.1 _) ?_
  change (F (u,v)).2 = (F (u,0)).2 + lin x v
  have split : (u,v) = (u,0) + eps (v,0) := by simp [eps]
  rw [split,map_add,h.2,Prod.snd_add]
  exact congrArg (_ + ·) (h.1 (v,0))

theorem lift_bijective (hx : x ∈ gl d) (D : Endom d) :
    Function.Bijective (lift x D) := by
  have hi : Function.Injective (lift x D) := by
    rintro ⟨u,v⟩ ⟨w,z⟩ h
    change (lin x u,D u + lin x v) = (lin x w,D w + lin x z) at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have h₃ := (equiv hx).injective h₁
    subst w
    exact Prod.ext rfl ((equiv hx).injective (add_left_cancel h₂))
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def FirstOrder (b c : Law d) (x : Entries d) : Set (ThickEnd d) :=
  {F | Lifts x F ∧ Function.Bijective F ∧
    ∀ u v, F (product b u v) = product c (F u) (F v)}

theorem lift_iff (hx : x ∈ space b c) (D : Endom d) :
    lift x D ∈ FirstOrder b c x ↔ D ∈ variations b c x := by
  have H : ∀ u v, lin x (b u v) = c (lin x u) (lin x v) := hx.2
  constructor
  · intro h u v
    have hh := congrArg Prod.snd (h.2.2 (u,0) (v,0))
    change D (b u v) + lin x (b 0 v + b u 0) =
      c (D u + lin x 0) (lin x v) + c (lin x u) (D v + lin x 0) at hh
    simpa using hh
  intro h
  refine ⟨lift_spec _ _,lift_bijective hx.1 _,?_⟩
  rintro ⟨u,v⟩ ⟨w,z⟩
  refine Prod.ext (H u w) ?_
  change D (b u w) + lin x (b v w + b u z) =
    c (D u + lin x v) (lin x w) + c (lin x u) (D w + lin x z)
  simp only [h u w,map_add,H,LinearMap.add_apply]
  abel

def liftsEquiv (hx : x ∈ space b c) : variations b c x ≃ FirstOrder b c x where
  toFun D := ⟨lift x D.val,(lift_iff hx _).mpr D.property⟩
  invFun F := ⟨coeff F.val,(lift_iff hx _).mp (F.property.1.unique ▸ F.property)⟩
  left_inv _ := Subtype.ext (coeff_lift _ _)
  right_inv F := Subtype.ext F.property.1.unique.symm

def firstOrderEquiv (hx : x ∈ space b c) : lawDerivations b ≃ FirstOrder b c x :=
  (translate hx).toEquiv.trans (liftsEquiv hx)

theorem firstOrderEquiv_apply (hx : x ∈ space b c) (D : lawDerivations b) (u v : Vec d) :
    (firstOrderEquiv hx D).val (u,v) = (lin x u,lin x (D.val u) + lin x v) := rfl

end FiniteHilbert.LawIsom
