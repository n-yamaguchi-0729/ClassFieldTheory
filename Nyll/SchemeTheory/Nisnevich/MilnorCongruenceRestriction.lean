/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionSheafify
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionFibre
public import Nyll.SchemeTheory.Nisnevich.Relative
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Relative coefficients on a Nisnevich test scheme

Restriction identifies the reduction map with reduction by the
pulled-back ideal. The induced comparison on relative kernels is
natural in the modulus.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} (P : X.Etale) (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})
    (I : X.IdealSheafData)

local notation "F" => Functor.obj (coefficients P.left) A

/-- Coefficients on the schematic closed fibre commute with restriction. -/
def restrictOnClosedIso :
    (restrictSheaf P).obj (onClosed A I) ≅ onClosed A (I.comap P.hom) :=
  restrictCoefficientsIso P A (closedFibre I) ≪≫
    (F).mapIso (Iso.op (restrictClosedFibreIso P I))

/-- The comparison respects the original reduction on sections. -/
theorem restrictReduce :
    (restrictSheaf P).map (reduce A I) ≫ (restrictOnClosedIso P A I).hom =
      (restrictAbsoluteIso P A).hom ≫ reduce A (I.comap P.hom) := by
  change (restrictSheaf P).map (((coefficients X).obj A).map (closedι I).op) ≫
      (restrictCoefficientsIso P A (closedFibre I)).hom ≫
        (F).map (restrictClosedFibreIso P I).hom.op =
    (restrictCoefficientsIso P A (underlying X)).hom ≫ (F).map (closedι (I.comap P.hom)).op
  rw [← Category.assoc, restrictCoefficientsIso_naturality, Category.assoc,
    ← Functor.map_comp, ← op_comp, restrictClosedFibreIso_ι]
  rfl

variable {I} {J : X.IdealSheafData}

/-- Naturality of the closed comparison with respect to inclusion of ideals. -/
theorem restrictReduceFurther (h : I ≤ J) :
    (restrictSheaf P).map (reduceFurther A h) ≫ (restrictOnClosedIso P A J).hom =
      (restrictOnClosedIso P A I).hom ≫ reduceFurther A (IdealSheafData.comap_mono P.hom h) := by
  change (restrictSheaf P).map (((coefficients X).obj A).map (shrink h).op) ≫
      (restrictCoefficientsIso P A (closedFibre J)).hom ≫
        (F).map (restrictClosedFibreIso P J).hom.op =
    ((restrictCoefficientsIso P A (closedFibre I)).hom ≫
        (F).map (restrictClosedFibreIso P I).hom.op) ≫
      (F).map (shrink (IdealSheafData.comap_mono P.hom h)).op
  rw [← Category.assoc, restrictCoefficientsIso_naturality, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, restrictClosedFibreIso_shrink]

variable (I)

/-- Relative sheaves restrict to the relative sheaves of the pulled-back ideal. -/
def restrictRelativeIso :
    (restrictSheaf P).obj (relative A I) ≅ relative A (I.comap P.hom) :=
  PreservesKernel.iso (restrictSheaf P) (reduce A I) ≪≫
    kernel.mapIso _ _ (restrictAbsoluteIso P A) (restrictOnClosedIso P A I) (restrictReduce P A I)

theorem restrictRelativeIso_ι :
    (restrictRelativeIso P A I).hom ≫ kernel.ι (reduce A (I.comap P.hom)) =
      (restrictSheaf P).map (kernel.ι (reduce A I)) ≫ (restrictAbsoluteIso P A).hom := by
  rw [restrictRelativeIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom, kernel.lift_ι,
    ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]

variable {I}

/-- The comparison on relative coefficients is natural in the modulus. -/
theorem restrictRelativeIso_relax (h : I ≤ J) :
    (restrictSheaf P).map (relax A h) ≫ (restrictRelativeIso P A J).hom =
      (restrictRelativeIso P A I).hom ≫ relax A (IdealSheafData.comap_mono P.hom h) := by
  apply (cancel_mono (kernel.ι (reduce A (J.comap P.hom)))).mp
  rw [Category.assoc, Category.assoc, relax_ι, restrictRelativeIso_ι, restrictRelativeIso_ι,
    ← Category.assoc, ← Functor.map_comp, relax_ι]

end AlgebraicGeometry.Scheme.Nisnevich
