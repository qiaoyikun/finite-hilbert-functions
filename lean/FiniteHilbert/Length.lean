import FiniteHilbert.Classification
import HilbertModality.CountFinite

noncomputable section
open HilbertModality HilbertModality.Counts
namespace FiniteHilbert.Length


/-- The actual summands, before using any of the closed formulas. -/
def size (H : HF) := (Nat.card (Classes H), coverCount (Classes H))

theorem size_of_row {H : HF} (r : Row H) : size H = r.numbers :=
  Prod.ext r.counts.vertices r.counts.covers

/-- Each different function occurs once. The companion library proves
the finiteness of this set using the finite list. -/
def functions (l : ℕ) : Finset HF := (finite_counted.size l).finite.toFinset

theorem mem_functions {l : ℕ} {H : HF} :
    H ∈ functions l ↔ (Nonempty (Classes H) ∧ Finite (Classes H)) ∧ H.sum = l := by
  rw [functions,Set.Finite.mem_toFinset,finite_list,← mem_finiteList]
  rfl

def num (l : ℕ) := (functions l).card
def totals (l : ℕ) : ℕ × ℕ := ∑ H ∈ functions l, size H
def vertices (l : ℕ) := ∑ H ∈ functions l, Nat.card (Classes H)
def covers (l : ℕ) := ∑ H ∈ functions l, coverCount (Classes H)

theorem totals_eq (l : ℕ) : totals l = (vertices l,covers l) :=
  Prod.ext Prod.fst_sum Prod.snd_sum

theorem num_eq (l : ℕ) : num l = numFinite l := by
  rw [num,functions,← Set.ncard_eq_toFinset_card _ (finite_counted.size l).finite]
  exact (finite_counted.size l).card

theorem num_f : num = f := funext fun l ↦ (num_eq l).trans (f_eq l).symm

/-- A weighted count for a single fibre. The witness allows us to
reindex sums before passing to an explicit formula. -/
def SumOn (S : Set HF) (w : ℕ × ℕ) :=
  ∃ s : Finset HF, (∀ H, H ∈ s ↔ H ∈ S) ∧ ∑ H ∈ s, size H = w

variable {S T : Set HF} {u v : ℕ × ℕ}

theorem SumOn.union (h : SumOn S u) (h' : SumOn T v) (hd : Disjoint S T) :
    SumOn (S ∪ T) (u+v) := by
  obtain ⟨s,hs,hu⟩ := h
  obtain ⟨t,ht,hv⟩ := h'
  have hh : Disjoint s t := Finset.disjoint_left.mpr
    (fun x hx hy ↦ Set.disjoint_left.mp hd ((hs x).mp hx) ((ht x).mp hy))
  exact ⟨s ∪ t,fun H ↦ by simp only [Finset.mem_union,Set.mem_union,hs,ht],
    by rw [Finset.sum_union hh,hu,hv]⟩

theorem SumOn.interval (a b : ℕ) (g : ℕ → HF) (r : HF → ℕ) (w : ℕ → ℕ × ℕ)
    (hin : ∀ i, a ≤ i → i ≤ b → g i ∈ S ∧ r (g i) = i ∧ size (g i) = w i)
    (hout : ∀ H ∈ S, a ≤ r H ∧ r H ≤ b ∧ g (r H) = H) :
    SumOn S (∑ i ∈ Finset.Icc a b, w i) := by
  have hg : Set.InjOn g ↑(Finset.Icc a b) := by
    intro i hi j hj he
    obtain ⟨hi,hi'⟩ := Finset.mem_Icc.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_Icc.mp hj
    exact (hin i hi hi').2.1.symm.trans ((congrArg r he).trans (hin j hj hj').2.1)
  refine ⟨(Finset.Icc a b).image g,?_,?_⟩
  · intro H
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,h,rfl⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp h
      exact (hin i hl hu).1
    intro h
    obtain ⟨hl,hu,hr⟩ := hout H h
    exact ⟨r H,Finset.mem_Icc.mpr ⟨hl,hu⟩,hr⟩
  rw [Finset.sum_image hg]
  exact Finset.sum_congr rfl (fun i hi ↦ (hin i (Finset.mem_Icc.mp hi).1
    (Finset.mem_Icc.mp hi).2).2.2)

structure Weighted (a b : ℕ) (S : Set HF) (w : ℕ → ℕ × ℕ) : Prop where
  band : ∀ H ∈ S, a ≤ finiteTag H ∧ finiteTag H ≤ b
  sum : ∀ l, SumOn (fiber S l) (w l)

variable {a b c d : ℕ} {w z : ℕ → ℕ × ℕ} {N : ℕ → ℕ}

theorem Weighted.join (h : Weighted a b S w) (h' : Weighted c d T z)
    (hd : b < c := by decide) (ha : a ≤ b := by decide) (hc : c ≤ d := by decide) :
    Weighted a d (S ∪ T) (fun l ↦ w l + z l) := by
  constructor
  · rintro H (hs|ht)
    · have := h.band H hs;omega
    have := h'.band H ht;omega
  intro l
  have he : fiber (S ∪ T) l = fiber S l ∪ fiber T l :=
    Set.ext fun _ ↦ or_and_right
  rw [he]
  apply (h.sum l).union (h'.sum l)
  exact Set.disjoint_left.mpr fun H hs ht ↦ hd.not_ge
    ((h'.band H ht.1).1.trans (h.band H hs.1).2)

theorem uniform (h : Counted finiteTag a b S N) (w : ℕ → ℕ × ℕ)
    (ht : ∀ H ∈ S, size H = w H.sum) : Weighted a b S (fun l ↦ N l • w l) := by
  refine ⟨h.band,fun l ↦ ?_⟩
  obtain ⟨hf,hc⟩ := h.size l
  rw [Set.ncard_eq_toFinset_card _ hf] at hc
  refine ⟨hf.toFinset,fun _ ↦ hf.mem_toFinset,?_⟩
  rw [← hc,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro H hh
  obtain ⟨hs,hl⟩ := hf.mem_toFinset.mp hh
  exact (ht H hs).trans (congrArg w hl)

theorem Weighted.totals (h : Weighted a b finiteList w) (l : ℕ) : totals l = w l := by
  obtain ⟨s,hs,hw⟩ := h.sum l
  have he : functions l = s := Finset.ext fun H ↦
    (Set.Finite.mem_toFinset _).trans (hs H).symm
  rwa [Length.totals,he]

end FiniteHilbert.Length
