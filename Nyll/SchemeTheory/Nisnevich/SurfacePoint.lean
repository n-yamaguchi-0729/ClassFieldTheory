/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SurfaceCohomology
public import Nyll.SchemeTheory.Nisnevich.PuncturedMilnor
public import Nyll.SchemeTheory.Nisnevich.HenselianConiveau
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal

/-! # The local fundamental class on a henselian regular surface

Localization and the Gersten calculation on the puncture identify
degree-two cohomology with support at the closed point, with Milnor
coefficients in degree two, with the integers. A regular parameter flag
gives the positive generator, independently of the flag. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor RingMilnor.Surface

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)

local notation "Y" => puncturedSpectrum R
local notation "M" => absolute (symbolsFunctor 2) (Y)

local notation "X" => Spec (CommRingCat.of R)
local notation "F" => absolute (symbolsFunctor 2) (X)
local notation "z" => closedPointOfLocal R

attribute [local instance] punctured_noetherian

theorem punctured_regular_normal (R : Type u) [CommRing R] [IsRegularLocalRing R] :
    IsNormal (puncturedSpectrum R) := by
  have : IsNormal (Spec (.of R)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed R)
  exact isNormal_of_etale (puncturedSpectrumInclusion R)

include hdim in
theorem punctured_regular_integral : IsIntegral (puncturedSpectrum R) := by
  have : Nonempty (puncturedSpectrum R) :=
    puncturedSpectrum_nonempty_of_one_le_ringKrullDim R (by rw [hdim]; norm_num)
  exact isIntegral_of_isOpenImmersion (puncturedSpectrumInclusion R)

attribute [local instance] punctured_regular_normal

variable [HenselianLocalRing R]

local notation "L" => henselianAbsolutePunctureEquiv (z)
  (Eq.symm (punctured_singleton_local R)) (Iso.refl _) (symbolsFunctor 2) 0

include hdim in
/-- Codimension-two local Milnor cohomology of a henselian regular local surface. -/
def surfacePointCohomologyEquiv : PointH (F) (z).val 2 ≃+ ℤ := by
  let := punctured_regular_integral hdim
  exact (L).trans (puncturedSurfaceCohomologyEquiv hdim)

include hdim in
/-- The class of a family of functions, obtained by the two successive boundaries. -/
def surfacePointClass : Residues R →+ PointH (F) (z).val 2 := by
  let := punctured_regular_integral hdim
  exact (L).symm.toAddMonoidHom.comp (puncturedSurfaceClass hdim)

theorem surfacePointCohomologyEquiv_class (b : Residues R) :
    surfacePointCohomologyEquiv hdim (surfacePointClass hdim b) = cycle hdim b := by
  have := punctured_regular_integral hdim
  change puncturedSurfaceCohomologyEquiv hdim ((L) ((L).symm (puncturedSurfaceClass hdim b))) = _
  rw [AddEquiv.apply_symm_apply, puncturedSurfaceCohomologyEquiv_class]

theorem surfacePointCohomologyEquiv_symm (f : ParameterFlag R) (n : ℤ) :
    (surfacePointCohomologyEquiv hdim).symm n = surfacePointClass hdim (f.splitting n) := by
  apply (surfacePointCohomologyEquiv hdim).injective
  rw [AddEquiv.apply_symm_apply, surfacePointCohomologyEquiv_class, f.cycle_splitting]

theorem surfacePointCohomologyEquiv_generator (f : ParameterFlag R) :
    surfacePointCohomologyEquiv hdim (surfacePointClass hdim f.generator) = 1 :=
  (surfacePointCohomologyEquiv_class hdim f.generator).trans (f.cycle_generator hdim)

theorem surfacePointClass_independent (f g : ParameterFlag R) :
    surfacePointClass hdim f.generator = surfacePointClass hdim g.generator :=
  (surfacePointCohomologyEquiv hdim).injective
    ((surfacePointCohomologyEquiv_generator hdim f).trans
      (surfacePointCohomologyEquiv_generator hdim g).symm)

end AlgebraicGeometry.Scheme.Nisnevich
