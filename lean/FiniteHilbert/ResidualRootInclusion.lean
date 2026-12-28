import FiniteHilbert.AdditionalEigenvectors

/-! The support of a maximal regular restriction contains the residual roots and at most d others. -/
noncomputable section
open HilbertModality Module LinearMap
open FiniteHilbert.SymSq FiniteHilbert.Congruence FiniteHilbert.RegularPencil
namespace FiniteHilbert.Segre.Kronecker

open Compression
open scoped Classical
variable {m n r k : ℕ} {B : Projection m 2} {A Z : Projection n 2} {H : Projection r 2}
variable {I J : Submodule ℂ (Vec m)} {N : Blocks ℂ} {t : ℂ} {L : List ℕ}
variable {f : Vec m →ₗ[ℂ] Vec n}
variable {q : I →ₗ[ℂ] Vec r} {D : Blocks ℂ} {d : ℕ}

theorem FactorsOn.support (he : FactorsOn B H q) (hb : SymSq.Fixed.Has B N)
    (hh : SymSq.Fixed.Has H D) (hm : m = r+2*d) (hi : m ≤ finrank ℂ I + d) :
    rootsOf D ⊆ rootsOf N ∧ (rootsOf N \ rootsOf D).card ≤ d := by
  constructor
  · intro t ht
    by_contra hn
    exact (off_support hh t).mp (he.full ((off_support hb t).mpr hn) hm hi).1 ht
  obtain ⟨h,hr⟩ := hb
  let S := rootsOf N \ rootsOf D
  let J := (ker q).map I.subtype
  have hf (i : ↥S) : ∃ v : J, (op h).HasEigenvector i.val v.val := by
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp i.property
    exact he.away h hr hm hi ht ((off_support hh _).mpr hn)
  choose v hv using hf
  have hl : LinearIndependent ℂ v :=
    LinearIndependent.of_comp J.subtype ((op h).eigenvectors_linearIndependent'
      (fun i : ↥S ↦ i.val) Subtype.val_injective _ hv)
  have hj : finrank ℂ J = d := he.flag.2.1.trans (he.full h hm hi).2.2.1
  simpa only [Fintype.card_coe,hj] using hl.fintype_card_le_finrank

end FiniteHilbert.Segre.Kronecker
