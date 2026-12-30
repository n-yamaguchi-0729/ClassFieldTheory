/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.IntegralTransition
public import Nyll.SchemeTheory.RingTheory.CurveCovers.LiftMarkings
public import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Global constants of two reciprocal finite charts

Every valuation ring containing the constants contains at least one
parameter, hence every function regular on both charts. This computes the
intersection even before the affine rings are identified with schemes.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S F : Type*} [Field k] [CommRing S] [Field F] [Algebra k S] [Algebra k F]
  [Algebra k[X] S] [IsScalarTower k k[X] S] [Module.Finite k[X] S]

private lemma valuation_mem (l : S →ₐ[k] F) (V : ValuationSubring F)
    (hv : ∀ a, algebraMap k F a ∈ V) (ht : l (algebraMap k[X] S X) ∈ V) (x : S) :
    l x ∈ V := by
  let c : k →+* V := (algebraMap k F).codRestrict V hv
  have hi := integral_over_parameter l c (fun _ ↦ rfl)
    (⟨_, ht⟩ : V) rfl x
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact ha ▸ a.property

variable {T : Type*} [CommRing T] [Algebra k T] [Algebra k[X] T]
    [IsScalarTower k k[X] T] [Module.Finite k[X] T] [IsAlgClosed k]

/-- A function regular on both charts belongs to the constant field. -/
theorem common_constant (l : S →ₐ[k] F) (r : T →ₐ[k] F)
    (h : l (algebraMap k[X] S X) * r (algebraMap k[X] T X) = 1)
    {x : S} {y : T} (he : l x = r y) : ∃ a : k, l x = algebraMap k F a := by
  have hx : l x ∈ (integralClosure k F).toSubring := by
    by_contra hn
    obtain ⟨V, hv, hne⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
    have hc (a : k) : algebraMap k F a ∈ V := hv ((integralClosure k F).algebraMap_mem a)
    apply hne
    rcases V.mem_or_inv_mem (l (algebraMap k[X] S X)) with hl | hr
    · exact valuation_mem l V hc hl x
    · rw [he]
      rw [inv_eq_of_mul_eq_one_right h] at hr
      exact valuation_mem r V hc hr y
  obtain ⟨a, ha⟩ := IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := k) (K := integralClosure k F) |>.surjective (⟨_, hx⟩ : integralClosure k F)
  exact ⟨a, congrArg Subtype.val ha.symm⟩

/-- The global sections vanishing over infinity are zero. -/
theorem negative_section_zero [FaithfulSMul k[X] T]
    (l : S →ₐ[k] F) (r : T →ₐ[k] F) (hl : Function.Injective l) (hr : Function.Injective r)
    (h : l (algebraMap k[X] S X) * r (algebraMap k[X] T X) = 1)
    (x : S) (y : T) (he : l (algebraMap k[X] S X) * l x = r y) : x = 0 := by
  have hx : l x = r (algebraMap k[X] T X * y) := by
    rw [map_mul, ← he, ← mul_assoc, mul_comm (r _), h, one_mul]
  obtain ⟨a, ha⟩ := common_constant l r h hx
  have hy : algebraMap k[X] T X * y = algebraMap k T a := by
    apply hr
    rw [← hx, ha, AlgHom.commutes]
  obtain ⟨φ, hφ⟩ := lift_point T (aeval (0 : k) : k[X] →ₐ[k] k)
  have hz := congrArg φ hy
  rw [map_mul, hφ, aeval_X, zero_mul, AlgHom.commutes, Algebra.algebraMap_self_apply] at hz
  exact hl (by rw [ha, ← hz, map_zero, map_zero])

end Algebra.CurveCovers
