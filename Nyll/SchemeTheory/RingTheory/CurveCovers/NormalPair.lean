/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ChartConstants

/-! # Constructing the two charts from normal subrings of a common field -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]
variable [IsAlgClosed k] [IsDomain S] [IsDomain T]
  [Module.Finite k[X] S] [Module.Finite k[X] T] [FaithfulSMul k[X] T]
  [IsIntegrallyClosed S] [IsIntegrallyClosed T] [Algebra S F] [Algebra T F]
  [IsFractionRing S F] [IsFractionRing T F] [IsScalarTower k S F] [IsScalarTower k T F]

/-- Image in the function field of the parameter of a finite chart. -/
def parameter (k S F : Type*) [Field k] [CommRing S] [Field F] [Algebra k[X] S] [Algebra S F] :
    F := algebraMap S F (algebraMap k[X] S X)

/-- The reciprocal normal charts in a common function field satisfy all
the required bounded pole and intersection properties. -/
def normalPair (h : parameter k S F * parameter k T F = 1) : AffinePair k S T F where
  l := IsScalarTower.toAlgHom k S F
  r := IsScalarTower.toAlgHom k T F
  il := IsFractionRing.injective S F
  ir := IsFractionRing.injective T F
  inv := h
  clear_l x := clear_parameter (IsScalarTower.toAlgHom k S F) (algebraMap k[X] T X) h x
  clear_r y := by
    have he : parameter k T F * parameter k S F = 1 := (mul_comm _ _).trans h
    obtain ⟨n, x, hx⟩ := clear_parameter (IsScalarTower.toAlgHom k T F) (algebraMap k[X] S X) he y
    refine ⟨n, x, ?_⟩
    change algebraMap S F x = parameter k S F ^ n * _
    rw [hx]
    change _ = parameter k S F ^ n * (parameter k T F ^ n * algebraMap S F x)
    rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul]
  neg := negative_section_zero _ _ (IsFractionRing.injective S F) (IsFractionRing.injective T F) h

end Algebra.CurveCovers
