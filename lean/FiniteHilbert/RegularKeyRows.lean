import FiniteHilbert.RegularKeyModel

/-! Flattening the reported rows preserves every cover exactly once. -/
open HilbertModality
namespace FiniteHilbert.Segre.Collision

variable {n m r : ℕ} {x y : Classes [1,n,2]} {ks : List RegKey}
  {z w : RegKey} {u : Vec n}

def regularRows (n : ℕ) (ks : List RegKey) :=
  ks.map fun z ↦ (z,lowerKeys n z)

def keyArrows (n : ℕ) (ks : List RegKey) :=
  (regularRows n ks).flatMap fun t ↦ t.2.map (Prod.mk t.1)

theorem regularRows_keys (n : ℕ) (ks : List RegKey) : (regularRows n ks).map Prod.fst = ks := by
  simp [regularRows,Function.comp_def]

theorem keyArrows_nodup (n : ℕ) (h : ks.Nodup) : (keyArrows n ks).Nodup := by
  rw [keyArrows,regularRows,List.flatMap_map]
  refine List.nodup_flatMap.mpr ⟨fun z _ ↦
    (lowerKeys_nodup n z).map (fun _ _ e ↦ (Prod.mk.inj e).2),
    h.pairwise_of_forall_ne ?_⟩
  intro a _ b _ h
  apply List.disjoint_iff_ne.mpr
  intro s hs t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  exact fun e ↦ h (Prod.mk.inj e).1

theorem mem_keyArrows : (z,w) ∈ keyArrows n ks ↔ z ∈ ks ∧ w ∈ lowerKeys n z := by
  simp [keyArrows,regularRows,List.flatMap_map]

theorem KeyModel.steps (D : KeyModel x ks) :
    (z,w) ∈ keyArrows n ks ↔
      ∃ a b : regularBelow x, b.val ⋖ a.val ∧ z = D.code a ∧ w = D.code b := by
  rw [mem_keyArrows,D.keys]
  constructor
  · rintro ⟨⟨a,rfl⟩,h⟩
    obtain ⟨b,he,rfl⟩ := (D.lower _ _).mp h
    exact ⟨a,b,he,rfl,rfl⟩
  rintro ⟨a,b,he,rfl,rfl⟩
  exact ⟨⟨a,rfl⟩,(D.lower _ _).mpr ⟨b,he,rfl⟩⟩

theorem KeyModel.step (D : KeyModel x ks) (a b : regularBelow x) :
    (D.code a,D.code b) ∈ keyArrows n ks ↔ b.val ⋖ a.val := by
  rw [D.steps]
  constructor
  · rintro ⟨c,d,h,he,he'⟩
    rwa [D.inj he,D.inj he']
  intro h; exact ⟨a,b,h,rfl,rfl⟩

end FiniteHilbert.Segre.Collision
