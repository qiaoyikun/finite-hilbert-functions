import FiniteHilbert.DependentResidualArrow

/-! Identify the order on an index locus with a regular order and an optional bottom. -/
noncomputable section
open HilbertModality
namespace FiniteHilbert.Segre.Kronecker

open Collision Deformation Compression
open scoped Classical
variable {n r : ℕ} {x y : Classes [1,n,2]} {u v : Classes [1,r,2]}
  {L : List ℕ} {P : Blocks ℂ} {rows : List (Blocks ℂ)}

theorem index_order_zero (hd : n = r + blockSize L) (hk : ¬ ∃ k ∈ L, 0 < k) :
    ∃ e : RegularClasses r ≃o indexSet n L r, ∀ u, Extends L u.val (e u).val := by
  have h : dependentSet n L r = ∅ := Set.not_nonempty_iff_eq_empty.mp
    fun h ↦ hk (dependent_nonempty.mp h).2
  rw [index_union,h,Set.union_empty]
  exact extend_orderIso hd (Set.Subset.refl _)

theorem index_order_positive (hd : n = r + blockSize L) (hk : ∃ k ∈ L, 0 < k) :
    ∃ e : WithBot (RegularClasses r) ≃o indexSet n L r,
      (e ⊥).val ∈ dependentSet n L r ∧ ∀ u : RegularClasses r, Extends L u.val (e u).val := by
  obtain ⟨y,hy⟩ := dependent_nonempty.mpr ⟨hd,hk⟩
  have hm : y ∈ indexSet n L r := by rw [index_union]; exact .inr hy
  choose f hf using fun u : RegularClasses r ↦ extends_iff.mpr ⟨hd,u.property⟩
  let g : WithBot (RegularClasses r) → indexSet n L r :=
    WithBot.recBotCoe ⟨y,hm⟩ (fun u ↦ ⟨f u,extends_mem (hf u)⟩)
  have he (a b) : g a ≤ g b ↔ a ≤ b := by
    induction a using WithBot.recBotCoe with
    | bot => exact iff_of_true (dependent_le (g b).property hy) bot_le
    | coe a =>
      induction b using WithBot.recBotCoe with
      | bot => exact iff_of_false (dependent_lt (hf a) hy).not_ge (WithBot.bot_lt_coe _).not_ge
      | coe b =>
        rw [WithBot.coe_le_coe]
        exact (hf b).le_iff (hf a)
  have hi : Function.Injective g := fun a b h ↦
    le_antisymm ((he a b).mp h.le) ((he b a).mp h.ge)
  have ho : Function.Surjective g := by
    rintro ⟨x,hx⟩
    by_cases hn : y = x
    · exact ⟨⊥,Subtype.ext hn⟩
    obtain ⟨u,hu⟩ := extends_above_dependent hx hy hn
    let a : RegularClasses r := ⟨u,hu.regular⟩
    exact ⟨a,Subtype.ext (((hf a).eq_iff hu).mpr ⟨.refl _,rfl⟩)⟩
  exact ⟨⟨Equiv.ofBijective g ⟨hi,ho⟩,fun {_ _} ↦ he _ _⟩,hy,hf⟩

end FiniteHilbert.Segre.Kronecker
