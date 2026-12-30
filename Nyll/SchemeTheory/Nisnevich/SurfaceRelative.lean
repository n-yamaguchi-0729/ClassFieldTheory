/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedMilnor
public import Nyll.SchemeTheory.Nisnevich.CurveRelative
public import Nyll.SchemeTheory.Nisnevich.PuncturedCurve
public import Nyll.SchemeTheory.Nisnevich.HenselianConiveau

/-! # Local presentation on a henselian surface with modulus

Puncturing the local spectrum gives an integral curve, whose
generic-to-closed presentation computes the local group at the
closed point of the surface. The presentation uses all codimension-one
points, including branches contained in the support of the modulus. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open scoped DirectSum
open RingMilnor

attribute [local instance] punctured_noetherian

variable {R : Type u} [CommRing R] [HenselianLocalRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegral (puncturedSpectrum R)] (hdim : ringKrullDim R = 2)

local notation "X" => Spec (CommRingCat.of R)
local notation "Y" => puncturedSpectrum R
local notation "z" => closedPointOfLocal R
local notation "j" => puncturedSpectrumInclusion R
local notation "hd" => height_generic_punctured R hdim

variable {I J : (Spec (CommRingCat.of R)).IdealSheafData}
    (hi : genericPoint (Spec (CommRingCat.of R)) ∉ I.support)
    (hj : genericPoint (Spec (CommRingCat.of R)) ∉ J.support)

omit [IsNoetherianRing R] in
include hi in
theorem punctured_generic_notMem :
    genericPoint (Y) ∉ (I.comap (j)).support := by
  rw [IdealSheafData.support_comap]
  change (j) (genericPoint (Y)) ∉ I.support
  rw [genericPoint_eq_of_isOpenImmersion]
  exact hi

local notation "M" I:max d:max => relative (symbolsFunctor d) (IdealSheafData.comap I (j))
local notation "δ" h:max d:max => curveRelativeDifferential (hd) (punctured_generic_notMem h) d

/-- The relation group is the image of the generic Milnor group of the puncture. -/
def surfaceRelativeEquiv (d : ℕ) :
    ((⨁ p : closedPoints (Y), PointH (M I d) p.val 1) ⧸ (δ hi d).range) ≃+
      PointH (relative (symbolsFunctor d) I) (z).val 2 :=
  (curveRelativeCohomologyEquiv (hd) (punctured_generic_notMem hi) d).trans
    (henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
      (Iso.refl _) (symbolsFunctor d) I 0).symm

theorem surfaceRelativeEquiv_mk {d : ℕ}
    (b : ⨁ p : closedPoints (Y), PointH (M I d) p.val 1) :
    surfaceRelativeEquiv hdim hi d (QuotientAddGroup.mk b) =
      (henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
        (Iso.refl _) (symbolsFunctor d) I 0).symm (localToGlobal (M I d) 1 b) := rfl

theorem surfaceRelativeEquiv_punctured {d : ℕ}
    (a : (⨁ p : closedPoints (Y), PointH (M I d) p.val 1) ⧸ (δ hi d).range) :
    henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
      (Iso.refl _) (symbolsFunctor d) I 0 (surfaceRelativeEquiv hdim hi d a) =
        curveRelativeCohomologyEquiv (hd) (punctured_generic_notMem hi) d a :=
  (henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
    (Iso.refl _) (symbolsFunctor d) I 0).apply_symm_apply
      (curveRelativeCohomologyEquiv (hd) (punctured_generic_notMem hi) d a)

theorem surfaceRelativeEquiv_relax (i : I ≤ J) {d : ℕ}
    (a : (⨁ p : closedPoints (Y), PointH (M I d) p.val 1) ⧸ (δ hi d).range) :
    pointMap (relax (symbolsFunctor d) i) (z).val 2 (surfaceRelativeEquiv hdim hi d a) =
      surfaceRelativeEquiv hdim hj d
        (curveRelativeMap (hd) (punctured_generic_notMem hi) (punctured_generic_notMem hj)
          (IdealSheafData.comap_mono (j) i) d a) := by
  apply (henselianRelativePunctureEquiv (z) (punctured_singleton_local R).symm
    (Iso.refl _) (symbolsFunctor d) J 0).injective
  rw [henselianRelativePunctureEquiv_relax, surfaceRelativeEquiv_punctured,
    surfaceRelativeEquiv_punctured]
  exact curveRelativeCohomologyEquiv_relax (hd) (punctured_generic_notMem hi)
    (punctured_generic_notMem hj) (IdealSheafData.comap_mono (j) i) a

end AlgebraicGeometry.Scheme.Nisnevich
