import FiniteHilbert.NineDouble
import FiniteHilbert.NineSubstitution

noncomputable section
open HilbertModality Module
namespace FiniteHilbert.Nine
open Spine

/-- Closed conditions on a sample of the lifted structure constants. -/
structure Test (P : Sample → Prop) : Prop where
  run : ∀ {m : ℕ} {β γ : Law m}, Degenerates β γ → ∀ S, PolySample S →
    (∀ w ∈ lawOrbit β, P (S w)) → P (S γ)

namespace Test
variable {P Q : Sample → Prop}

theorem and (h : Test P) (k : Test Q) : Test (fun s ↦ P s ∧ Q s) :=
  ⟨fun d S hS f ↦ ⟨h.run d S hS (fun w hw ↦ (f w hw).1),k.run d S hS (fun w hw ↦ (f w hw).2)⟩⟩

theorem zero {p : Sample → ℂ}
    (hp : ∀ {m : ℕ} {S : Law m → Sample}, PolySample S → PolyOn lawCoordinates (fun w ↦ p (S w))) :
    Test (fun s ↦ p s = 0) := ⟨fun d _ hS h ↦ d.zero (hp hS) h⟩

theorem eq {p q : Sample → ℂ}
    (hp : ∀ {m : ℕ} {S : Law m → Sample}, PolySample S → PolyOn lawCoordinates (fun w ↦ p (S w)))
    (hq : ∀ {m : ℕ} {S : Law m → Sample}, PolySample S → PolyOn lawCoordinates (fun w ↦ q (S w))) :
    Test (fun s ↦ p s = q s) :=
  ⟨fun d _ hS h ↦ sub_eq_zero.mp (d.zero ((hp hS).sub (hq hS))
    (fun w hw ↦ sub_eq_zero.mpr (h w hw)))⟩

theorem passive : Test (fun s ↦ s.p = 0) := zero fun h ↦ h.p
theorem rank : Test (fun s ↦ s.Δ = 0) := zero fun h ↦ (h.c.mul h.l).sub (h.d.pow 2)
theorem det : Test (fun s ↦ s.δ = 0) := zero fun h ↦ (h.f.mul h.j).sub (h.g.pow 2)
theorem mix : Test (fun s ↦ s.mix = 0) :=
  zero fun h ↦ ((h.c.mul h.j).sub (((PolyOn.const _ 2).mul h.d).mul h.g)).add (h.l.mul h.f)

theorem res : Test (fun s ↦ s.res = 0) := by
  apply zero
  intro m S h
  have hm := ((h.c.mul h.j).sub (((PolyOn.const _ 2).mul h.d).mul h.g)).add (h.l.mul h.f)
  exact (hm.pow 2).sub (((PolyOn.const _ 4).mul ((h.c.mul h.l).sub (h.d.pow 2))).mul
    ((h.f.mul h.j).sub (h.g.pow 2)))

theorem prop : Test (fun s ↦ s.Proportional) := by
  unfold Data.Proportional
  exact and (eq (fun h ↦ h.c.mul h.g) (fun h ↦ h.d.mul h.f)) (and
    (eq (fun h ↦ h.c.mul h.j) (fun h ↦ h.l.mul h.f))
    (eq (fun h ↦ h.d.mul h.j) (fun h ↦ h.l.mul h.g)))

theorem aligned : Test (fun s ↦ s.Aligned) := by
  unfold Data.Aligned
  exact and rank (and (eq (fun h ↦ h.a.mul h.d) (fun h ↦ h.b.mul h.c))
    (eq (fun h ↦ h.a.mul h.l) (fun h ↦ h.b.mul h.d)))

theorem tangent : Test (fun s ↦ s.Tangent) := by
  unfold Data.Tangent
  refine and aligned (and mix (zero ?_))
  intro m S h
  exact (((h.a.pow 2).mul h.j).sub ((((PolyOn.const _ 2).mul h.a).mul h.b).mul h.g)).add
    ((h.b.pow 2).mul h.f)

theorem null : Test (fun s ↦ s.Null) := by
  unfold Data.Null
  exact and (zero fun h ↦ h.c) (and (zero fun h ↦ h.d) (zero fun h ↦ h.l))

theorem empty : Test (fun s ↦ s.Empty) := by
  unfold Data.Empty
  exact and null (and (zero fun h ↦ h.f) (and (zero fun h ↦ h.g) (zero fun h ↦ h.j)))

theorem cubic : Test Sample.Double := by
  unfold Sample.Double
  exact and
    (zero fun h ↦ h.t.mul ((h.t.mul (h.c.pow 2)).add (((PolyOn.const _ 4).mul (h.a.pow 2)).mul h.u)))
    (zero fun h ↦ h.t.mul ((h.t.mul (h.l.pow 2)).add (((PolyOn.const _ 4).mul (h.b.pow 2)).mul h.v)))

theorem long : Test (fun s ↦ s.c = 0 ∧ s.l = 0) := and (zero fun h ↦ h.c) (zero fun h ↦ h.l)

end Test

variable {e m : ℕ} (B : BasisAt e m) {D E : Data}

theorem transfer (he : 3 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) {P : Sample → Prop} (hp : Test P)
    (hf : ∀ S, From B D S → P S) : P (measure e E) := by
  obtain ⟨S,hS,heq,hw⟩ := lift_sample B he hD hE
  rw [← heq]
  exact hp.run h S hS (fun z hz ↦ hf _ (hw z hz))

theorem transfer_passive (he : 3 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) (hp : D.p = 0) : E.p = 0 ∧ Data.Tests D E := by
  have ha {S : Sample} (hs : From B D S) := passive_tests B D he hD hp hs
  refine ⟨transfer B he hD hE h Test.passive (fun _ h ↦ (ha h).1),?_⟩
  exact ⟨fun a ↦ transfer B he hD hE h Test.res (fun _ h ↦ (ha h).2.res a),
    fun a ↦ transfer B he hD hE h Test.prop (fun _ h ↦ (ha h).2.prop a),
    fun a ↦ transfer B he hD hE h Test.rank (fun _ h ↦ (ha h).2.rank a),
    fun a b ↦ transfer B he hD hE h Test.mix (fun _ h ↦ (ha h).2.mix a b),
    fun a b c ↦ transfer B he hD hE h Test.det (fun _ h ↦ (ha h).2.det a b c),
    fun a ↦ transfer B he hD hE h Test.aligned (fun _ h ↦ (ha h).2.aligned a),
    fun a ↦ transfer B he hD hE h Test.tangent (fun _ h ↦ (ha h).2.tangent a),
    fun a ↦ transfer B he hD hE h Test.null (fun _ h ↦ (ha h).2.null a),
    fun a ↦ transfer B he hD hE h Test.empty (fun _ h ↦ (ha h).2.empty a)⟩

theorem active_zero (hD : Valid D) (hp : D.p ≠ 0) (ht : D.Tangent) : D.j = 0 := by
  obtain ⟨hb,hd,hl⟩ := active_side D hD hp
  have h := hD.1
  simp [hb,hd,hl] at h
  obtain ⟨_,hm,hp'⟩ := ht
  simp [Data.mix,Data.perp,hb,hd,hl] at hm hp'
  aesop

def Special (e : ℕ) (D : Data) : Prop :=
  D.Aligned ∧ D.l = 0 ∧ (if e = 3 then D.c^2 + 4*D.a^3*D.p = 0 else D.c = 0)

theorem special_passive (hp : D.p = 0) : Special e D ↔ D.Null := by
  constructor
  · rintro ⟨⟨hΔ,_,_⟩,hl,hc⟩
    simp [hp] at hc
    have hd : D.d = 0 := by simpa [Data.Δ,hl] using hΔ
    exact ⟨hc,hd,hl⟩
  rintro ⟨hc,hd,hl⟩
  simp [Special,Data.Aligned,Data.Δ,hp,hc,hd,hl]

theorem transfer_active (he : 3 ≤ e) (hD : Valid D) (hE : Valid E)
    (h : Degenerates (law B D) (law B E)) (hp : D.p ≠ 0) :
    E.Aligned ∧ (D.Tangent → E.Tangent) ∧ (Special e D → Special e E) := by
  have ha := transfer B he hD hE h Test.aligned (fun _ hs ↦ (aligned B D he hD hp hs).1)
  refine ⟨ha,fun ht ↦ transfer B he hD hE h Test.tangent
    (fun _ hs ↦ (aligned B D he hD hp hs).2 (active_zero hD hp ht)),?_⟩
  rintro ⟨_,_,hd⟩
  refine ⟨ha,?_⟩
  by_cases h3 : e = 3
  · subst e
    rw [if_pos rfl] at hd ⊢
    have ht := transfer B he hD hE h Test.cubic (fun _ hs ↦ cubic B D hD hp hd hs)
    simp [Sample.Double,measure] at ht
    exact ⟨ht.2,by linear_combination ht.1⟩
  rw [if_neg h3] at hd ⊢
  have ht := transfer B he hD hE h Test.long
    (fun _ hs ↦ long_zero D B (by omega) hD hp hd hs)
  exact ⟨ht.2,ht.1⟩

end FiniteHilbert.Nine
