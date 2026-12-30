/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Modulus
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Cofinal powers of the boundary ideal -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable {X : Scheme.{u}}

variable (U : X.Opens)

/-- The reduced boundary ideal with its `n + 1`-st power gives a modulus.
The first level already sees the whole boundary. -/
def boundaryPower (n : ℕ) : Modulus U := by
  let J := Scheme.IdealSheafData.vanishingIdeal U.compl
  refine ⟨J ^ (n + 1), (isModulus_iff U _).mpr ?_⟩
  intro x hx h
  exact h hx

theorem boundaryPower_mono : Monotone (fun n => OrderDual.toDual (boundaryPower U n)) := by
  intro m n h
  exact fun _ => Ideal.pow_le_pow_right (Nat.succ_le_succ h)

/-- On a noetherian compactification the reduced boundary powers are
cofinal among all admissible ideals. -/
theorem boundaryPower_cofinal [IsNoetherian X] (I : Modulus U) :
    ∃ n, boundaryPower U n ≤ I := by
  classical
  let J := Scheme.IdealSheafData.vanishingIdeal U.compl
  have hs : I.val.support ≤ U.compl :=
    fun x hx hu => (isModulus_iff U _).mp I.property x hu hx
  have hr : J ≤ I.val.radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact Scheme.IdealSheafData.vanishingIdeal_antimono hs
  have hi (V : X.affineOpens) : ∃ n : ℕ, J.ideal V ^ n ≤ I.val.ideal V := by
    have := IsLocallyNoetherian.component_noetherian V
    exact Ideal.exists_pow_le_of_le_radical_of_fg (hr V) (Ideal.fg_of_isNoetherianRing _)
  choose n hn using hi
  have ho : TopologicalSpace.IsOpenCover fun V : X.affineOpens => V.val :=
    iSup_affineOpens_eq_top X
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun V : X.affineOpens => V.val.isOpen) ho.iSup_set_eq_univ.ge
  refine ⟨s.sup n, Scheme.IdealSheafData.le_of_iSup_eq_top (fun i : s => i.val) ?_ ?_⟩
  · apply top_unique
    intro x hx
    obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.mp (hs hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hxV⟩
  intro i
  exact (Ideal.pow_le_pow_right ((Finset.le_sup i.property).trans (Nat.le_succ _))).trans
    (hn i.val)

end HigherDimensionalClassFieldTheory.KatoSaito
