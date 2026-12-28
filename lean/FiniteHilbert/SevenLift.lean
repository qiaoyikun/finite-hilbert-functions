import FiniteHilbert.SevenProbe

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Seven
open Spine

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}

structure PolySample (S : Law m → Sample) : Prop where
  a : PolyOn lawCoordinates (fun z ↦ (S z).a)
  b : PolyOn lawCoordinates (fun z ↦ (S z).b)
  c : PolyOn lawCoordinates (fun z ↦ (S z).c)
  v : PolyOn lawCoordinates (fun z ↦ (S z).v)
  w : PolyOn lawCoordinates (fun z ↦ (S z).w)

theorem move_probe {x y : Vec m} {z : Law m} (f g : Dual ℂ (Vec m))
    (T : Vec m ≃ₗ[ℂ] Vec m) (hT : ∀ a b, T (law B D a b) = z (T a) (T b)) :
    probe z (T x) (T y) f g = probe (law B D) x y (f.comp T.toLinearMap) (g.comp T.toLinearMap) := by
  simp only [probe,tri,LinearMap.comp_apply,LinearEquiv.coe_coe,hT]

theorem lift_y (he : 5 ≤ e) (hD : Valid D) (hE : Valid E) :
    ∃ y : Law m → Vec m, PolyVector y ∧ y (law B E) = Y B ∧
      ∀ z (T : Vec m ≃ₗ[ℂ] Vec m), (∀ a b, T (law B D a b) = z (T a) (T b)) →
        ∃ v ∈ K B 4, (D.d = 0 → v ∈ K B 3) ∧ T v = y z := by
  by_cases hd : D.d = 0
  · obtain ⟨y,hy,hy',hl⟩ := lift3 B he hD hE hd
    refine ⟨y,hy,hy',fun z T hT ↦ ?_⟩
    obtain ⟨v,hv,hv'⟩ := hl z T hT
    have h : K B 3 ≤ K B 4 := by
      apply Submodule.span_mono
      apply Set.image_mono
      rintro (i|i) hi
      · change e < i.val+1+3 at hi
        change e < i.val+1+4
        omega
      trivial
    exact ⟨v,h hv,fun _ ↦ hv,hv'⟩
  obtain ⟨y,hy,hy',hl⟩ := (tail B D he hD).lift (tail B E he hE) (K_mem B 4 .y)
  refine ⟨y,hy,hy',fun z T hT ↦ ?_⟩
  obtain ⟨v,hv,hv'⟩ := hl z T hT
  exact ⟨v,hv,fun h ↦ (hd h).elim,hv'⟩

theorem lift_sample (he : 5 ≤ e) (hD : Valid D) (hE : Valid E) :
    ∃ S : Law m → Sample, PolySample S ∧ S (law B E) = measure E ∧
      ∀ z ∈ lawOrbit (law B D), From D (S z) := by
  have hr : finrank ℂ (powerFromOne (law B D) 3) = finrank ℂ (powerFromOne (law B E) 3) := by
    rw [powers B D he hD,powers B E he hE]
  obtain ⟨f,hf,hf',hl⟩ := lift_dual _ _ _ hr (first B) (first_zero B E he hE)
  obtain ⟨y,hy,hy',hy''⟩ := lift_y B he hD hE
  let x := P B 1
  let g := last B he
  refine ⟨fun z ↦ probe z x (y z) (f z) g,?_,?_,?_⟩
  · have hx := PolyVector.const x
    have hg := PolyDual.const g
    exact ⟨hf _ ((hy.mul hx).mul hx),hf _ ((hy.mul hy).mul hx),hf _ ((hy.mul hy).mul hy),
      hg _ ((hy.mul hy).mul hx),hg _ ((hy.mul hy).mul hy)⟩
  · dsimp only
    rw [hf',hy']
    exact probe_read B E he
  rintro z ⟨T,hT⟩
  obtain ⟨u,hu⟩ := T.surjective x
  obtain ⟨v,hv,hv',heq⟩ := hy'' z T hT
  dsimp only
  rw [← hu,← heq,move_probe B _ _ T hT]
  apply probe_from B D he _ _ _ _ _ hv hv'
  intro a ha
  apply hl z ⟨T,hT⟩
  rw [map_powers hT]
  exact ⟨a,ha,rfl⟩

theorem last_transfer (he : 7 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) (hb : D.b = 0) (hc : D.c = 0)
    (hw : D.w = 0) : E.w = 0 := by
  have he' : 5 ≤ e := by omega
  obtain ⟨y,hy,hy',hl⟩ := (tail B D he' hD).lift (tail B E he' hE) (K_mem B 4 .y)
  have hz : tri (law B E) (y (law B E)) (y (law B E)) (y (law B E)) = 0 := by
    apply h.vanish ((hy.mul hy).mul hy)
    rintro z ⟨T,hT⟩
    obtain ⟨v,hv,hv'⟩ := hl z T hT
    have ht := deep_cube B D he hb hc hw hv
    unfold tri at ht
    rw [← hv',← hT,← hT,ht,map_zero]
  rw [hy'] at hz
  have hh := congrArg Sample.w (probe_read B E he')
  change last B he' (tri (law B E) (Y B) (Y B) (Y B)) = E.w at hh
  rw [hz,map_zero] at hh
  exact hh.symm

end FiniteHilbert.Seven
