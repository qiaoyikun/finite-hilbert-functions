import FiniteHilbert.DirectedCovers

/-! Split the edges of a product by the coordinate that changes. -/
noncomputable section
namespace FiniteHilbert.Segre.Collision

open scoped Classical
variable {A B : Type*} [PartialOrder A] [PartialOrder B]
  {S T U : Set A} {x y z : A}

def leftStep (e : Edges A) (b : B) : Edges (A × B) :=
  ⟨((e.val.1,b),(e.val.2,b)),Prod.covBy_iff.mpr (.inl ⟨e.property,rfl⟩)⟩

def rightStep (a : A) (e : Edges B) : Edges (A × B) :=
  ⟨((a,e.val.1),(a,e.val.2)),Prod.covBy_iff.mpr (.inr ⟨e.property,rfl⟩)⟩

def productSteps (A B : Type*) [PartialOrder A] [PartialOrder B] :
    (Edges A × B ⊕ A × Edges B) ≃ Edges (A × B) :=
  Equiv.ofBijective (Sum.elim (Function.uncurry leftStep) (Function.uncurry rightStep)) (by
    constructor
    · rintro (⟨e,b⟩|⟨a,e⟩) (⟨d,c⟩|⟨u,d⟩) h
      · have he : e = d := Subtype.ext (congrArg (fun v ↦ (v.val.1.1,v.val.2.1)) h)
        have hb : b = c := congrArg (fun v ↦ v.val.1.2) h
        rw [he,hb]
      · exact (d.property.ne ((show d.val.2 = b from congrArg (fun v ↦ v.val.2.2) h.symm).trans
          (congrArg (fun v ↦ v.val.1.2) h))).elim
      · exact (d.property.ne ((show d.val.2 = a from congrArg (fun v ↦ v.val.2.1) h.symm).trans
          (congrArg (fun v ↦ v.val.1.1) h))).elim
      have he : e = d := Subtype.ext (congrArg (fun v ↦ (v.val.1.2,v.val.2.2)) h)
      have ha : a = u := congrArg (fun v ↦ v.val.1.1) h
      rw [ha,he]
    rintro ⟨⟨⟨a,b⟩,⟨u,v⟩⟩,h⟩
    change (u,v) ⋖ (a,b) at h
    rcases Prod.covBy_iff.mp h with ⟨hu,hv⟩|⟨hv,hu⟩
    · change v = b at hv
      subst v
      exact ⟨.inl (⟨(a,u),hu⟩,b),rfl⟩
    change u = a at hu
    subst u
    exact ⟨.inr (a,⟨(b,v),hv⟩),rfl⟩)

theorem product_count (A B : Type*) [PartialOrder A] [PartialOrder B] [Finite A] [Finite B] :
    Nat.card (Edges (A × B)) =
      Nat.card (Edges A) * Nat.card B + Nat.card A * Nat.card (Edges B) := by
  rw [← Nat.card_congr (productSteps A B),Nat.card_sum,Nat.card_prod,Nat.card_prod]

end FiniteHilbert.Segre.Collision
