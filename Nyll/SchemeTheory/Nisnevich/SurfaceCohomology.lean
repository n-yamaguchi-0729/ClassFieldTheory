/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedCurve
public import Nyll.SchemeTheory.Nisnevich.CurveMilnor
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePunctured
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExact

/-! # Degree-one Milnor cohomology of a punctured regular surface

The geometric curve presentation is compared with the two-dimensional
Gersten complex over the local ring. The order map descends to the
isomorphism with the integers. A regular parameter flag describes its
inverse in terms of a single residue-field unit. -/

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

variable [IsIntegral (puncturedSpectrum R)] [IsNoetherian (puncturedSpectrum R)]
    [IsNormal (puncturedSpectrum R)]

local notation "hd" => height_generic_punctured R hdim

theorem puncturedCurveResidues (a : K (Y).functionField 2) :
    puncturedDivisorEquiv hdim (curveResidues (hd) 1 a) =
      residues R (puncturedFunctionEquiv R a) :=
  puncturedDivisorEquiv_residues hdim a _ (fun x => curveResidues_apply (hd) x a)

theorem puncturedCurveResidues_range :
    (curveResidues (hd) 1).range.map (puncturedDivisorEquiv hdim).toAddMonoidHom =
      (residues R).range := by
  have he : (puncturedDivisorEquiv hdim).toAddMonoidHom.comp (curveResidues (hd) 1) =
      (residues R).comp (puncturedFunctionEquiv R).toAddMonoidHom :=
    AddMonoidHom.ext (puncturedCurveResidues hdim)
  rw [AddMonoidHom.map_range, he, AddMonoidHom.range_comp,
    AddMonoidHom.range_eq_top_of_surjective (puncturedFunctionEquiv R).toAddMonoidHom
      (puncturedFunctionEquiv R).surjective, AddSubgroup.map_top]

/-- The Milnor cohomology of the puncture computed by orders along branches. -/
def puncturedSurfaceCohomologyEquiv : Sheaf.H.{u + 1} (M) 1 ≃+ ℤ :=
  (curveMilnorCohomologyEquiv (hd) 1).trans
    ((QuotientAddGroup.congr _ _ (puncturedDivisorEquiv hdim)
      (puncturedCurveResidues_range hdim)).trans (cycleEquiv hdim))

/-- The class of a finitely supported family of functions on the prime divisors. -/
def puncturedSurfaceClass : Residues R →+ Sheaf.H.{u + 1} (M) 1 :=
  (curveMilnorCohomologyEquiv (hd) 1).symm.toAddMonoidHom.comp
    ((QuotientAddGroup.mk' (curveResidues (hd) 1).range).comp
      (puncturedDivisorEquiv hdim).symm.toAddMonoidHom)

theorem puncturedSurfaceClass_apply (b : Residues R) :
    puncturedSurfaceClass hdim b =
      localToGlobal (M) 1 ((curveDivisorEquiv (hd) 1).symm ((puncturedDivisorEquiv hdim).symm b)) :=
  curveMilnorCohomologyEquiv_symm_mk (hd) ((puncturedDivisorEquiv hdim).symm b)

theorem puncturedSurfaceCohomologyEquiv_class (b : Residues R) :
    puncturedSurfaceCohomologyEquiv hdim (puncturedSurfaceClass hdim b) =
      cycle hdim b := by
  change puncturedSurfaceCohomologyEquiv hdim
    ((curveMilnorCohomologyEquiv (hd) 1).symm
      (QuotientAddGroup.mk ((puncturedDivisorEquiv hdim).symm b))) = _
  rw [puncturedSurfaceCohomologyEquiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact congrArg (cycle hdim) ((puncturedDivisorEquiv hdim).apply_symm_apply b)

theorem puncturedSurfaceCohomologyEquiv_symm (f : ParameterFlag R) (n : ℤ) :
    (puncturedSurfaceCohomologyEquiv hdim).symm n =
      puncturedSurfaceClass hdim (f.splitting n) := by
  apply (puncturedSurfaceCohomologyEquiv hdim).injective
  rw [AddEquiv.apply_symm_apply, puncturedSurfaceCohomologyEquiv_class, f.cycle_splitting]

end AlgebraicGeometry.Scheme.Nisnevich
