import FiniteHilbert.QuaternarySamples

/-! The arrow predicate inherited from all classes versus covers of the sampled order. -/
open HilbertModality
namespace FiniteHilbert.Segre.Four


namespace Label

def inherited (ls : List Label) (l : Label) := l.targets.filter (· ∈ ls)

def coversIn (ls : List Label) (l : Label) :=
  l.below.filter fun b ↦ decide (b ∈ ls) &&
    l.below.all (fun z ↦ decide (z ∉ ls ∨ b ∉ z.below))

variable {H : HF} (P : Panel H) {ls : List Label} {l b : Label}

theorem distinct_rows (ls : List Label) (l : Label) :
    (inherited ls l).Nodup ∧ (coversIn ls l).Nodup :=
  ⟨l.distinct_targets.1.filter _,l.distinct_targets.2.filter _⟩

theorem inherited_iff : b ∈ inherited ls l ↔ b ∈ ls ∧ b ∈ l.targets := by
  simp [inherited,and_comm]

theorem coversIn_iff : b ∈ coversIn ls l ↔
    b ∈ ls ∧ b ∈ l.below ∧ ∀ z ∈ l.below, z ∈ ls → b ∉ z.below := by
  simp only [coversIn,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hb,hm,h⟩
    exact ⟨hm,hb,fun z hz hzm ↦ (h z hz).resolve_left (not_not.mpr hzm)⟩
  rintro ⟨hm,hb,h⟩
  exact ⟨hb,hm,fun z hz ↦ or_iff_not_imp_left.mpr (fun hh ↦ h z hz (not_not.mp hh))⟩

theorem mem_realize : P.labels b.vertex ∈ Sample.realize P ls ↔ b ∈ ls := by
  constructor
  · rintro ⟨c,hc,he⟩
    exact (injective (P.labels.injective he)).symm ▸ hc
  exact fun h ↦ ⟨b,h,rfl⟩

theorem mem_below : P.labels b.vertex < P.labels l.vertex ↔ b ∈ l.below := by
  rw [below_correct]
  constructor
  · rintro ⟨c,hc,he⟩
    exact (injective (P.labels.injective he)).symm ▸ hc
  exact fun h ↦ ⟨b,h,rfl⟩

theorem inherited_correct (l : Label) (a : Classes H) :
    a ∈ Sample.realize P ls ∧ Arrow (P.labels l.vertex) a ↔
      ∃ b ∈ inherited ls l, a = P.labels b.vertex := by
  rw [targets_correct]
  constructor
  · rintro ⟨ha,b,hb,rfl⟩
    exact ⟨b,inherited_iff.mpr ⟨(mem_realize P).mp ha,hb⟩,rfl⟩
  rintro ⟨b,h,rfl⟩
  exact ⟨(mem_realize P).mpr (inherited_iff.mp h).1,b,(inherited_iff.mp h).2,rfl⟩

theorem coversIn_correct (hl : l ∈ ls) (a : Sample.realize P ls) :
    Arrow (⟨P.labels l.vertex,(mem_realize P).mpr hl⟩ : Sample.realize P ls) a ↔
      ∃ b ∈ coversIn ls l, a.val = P.labels b.vertex := by
  obtain ⟨x,hx⟩ := a
  obtain ⟨b,hb,rfl⟩ := hx
  constructor
  · intro h
    refine ⟨b,coversIn_iff.mpr ⟨hb,(mem_below P).mp h.lt,?_⟩,rfl⟩
    intro z hz hzm hbz
    exact h.2 (c := ⟨P.labels z.vertex,(mem_realize P).mpr hzm⟩)
      ((mem_below P).mpr hbz) ((mem_below P).mpr hz)
  rintro ⟨c,hc,he⟩
  have he' : b = c := injective (P.labels.injective he)
  subst c
  obtain ⟨_,h₁,h₂⟩ := coversIn_iff.mp hc
  refine ⟨(mem_below P).mpr h₁,?_⟩
  rintro ⟨y,hy⟩ hby hyl
  obtain ⟨z,hz,rfl⟩ := hy
  exact h₂ z ((mem_below P).mp hyl) hz ((mem_below P).mp hby)

end Label

namespace Label

variable {H : HF} (P : Panel H) {ls : List Label} {l b : Label}

theorem all_targets (hs : IsLowerSet (Sample.realize P ls)) (hl : l ∈ ls)
    (hb : b ∈ l.targets) : b ∈ ls :=
  (mem_realize P).mp (hs ((l.targets_correct P _).mpr ⟨b,hb,rfl⟩).lt.le
    ((mem_realize P).mpr hl))

theorem exact_rows (hs : IsLowerSet (Sample.realize P ls)) (hl : l ∈ ls) :
    (b ∈ inherited ls l ↔ b ∈ l.targets) ∧ (b ∈ coversIn ls l ↔ b ∈ l.targets) := by
  refine ⟨inherited_iff.trans (and_iff_right_of_imp (all_targets P hs hl)),?_⟩
  constructor
  · intro hb
    obtain ⟨hm,he,_⟩ := coversIn_iff.mp hb
    let u : Sample.realize P ls := ⟨P.labels b.vertex,(mem_realize P).mpr hm⟩
    have hu := (coversIn_correct P hl u).mpr ⟨b,hb,rfl⟩
    have ha : Arrow (P.labels l.vertex) (P.labels b.vertex) :=
      ⟨(mem_below P).mpr he,fun z hz h' ↦
        hu.2 (c := ⟨z,hs h'.le ((mem_realize P).mpr hl)⟩) hz h'⟩
    obtain ⟨c,hc,h⟩ := (l.targets_correct P _).mp ha
    exact (injective (P.labels.injective h)).symm ▸ hc
  intro h
  have ha := (l.targets_correct P _).mpr ⟨b,h,rfl⟩
  exact coversIn_iff.mpr ⟨all_targets P hs hl h,(mem_below P).mp ha.lt,
    fun z hz _ hb ↦ ha.2 ((mem_below P).mpr hb) ((mem_below P).mpr hz)⟩

theorem thin_difference :
    inherited Sample.thin (.core 14) = [.core 15] ∧
      coversIn Sample.thin (.core 14) = [.core 15,.core 18] := by decide

end Label

end FiniteHilbert.Segre.Four
