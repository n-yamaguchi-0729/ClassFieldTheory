/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormField
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianPlace
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Hilbert
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RayFields
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveClassicalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceAmple
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCompactificationReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCycleComparison
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormClassification
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushComparison
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSeparation
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowExistence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowStructure
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyCycles
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRayLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianClassification
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalReal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalTameArtin
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MainTheorem
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusTests
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitOpenReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameFiniteness
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentChowReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveCharacters
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveConstantNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MaximalAbelian
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProfiniteCompletion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameFiniteness
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameRayComparison

/-!
# Higher-dimensional global class field theory

Open `HigherDimensionalClassFieldTheory`. The base morphism is denoted by `p`
and the geometric base point by `z`. See `audit/KerzSchmidt/Usage.lean` for
examples using only this import.

* Over the integers, open `Wiesend.Mixed`. For a connected regular flat scheme,
  `arithmetic_class_field_theory` gives the full statement of Theorem 8.1.
  Use `(arithmetic_reciprocity p hX z).componentEquiv` and its inverse
  `.symm` for the induced isomorphism. On a regular integral dominant scheme,
  `point_mem_normSubgroup_iff_split` tests splitting in a finite abelian cover.
* Over a finite field, open `Wiesend`. Theorem 8.2 is `geometric_reciprocity`
  under its fibration hypothesis. For a smooth proper integral scheme use
  `properComponentSequence p z` directly. A `ComponentSequence` gives
  `.degreeZeroEquiv` on degree zero and `.arithmeticEquiv` with integral degrees.
* For proper schemes use `Wiesend.properEquiv` or `Wiesend.Mixed.chowEquiv`
  to pass to zero-cycle classes. In the arithmetic case
  `Wiesend.Mixed.arithmeticChowEquiv` takes values in the real-split quotient.
* For opens, distinguish the common-modulus limit
  (`Wiesend.Mixed.modulusReciprocity`) from the relative Milnor K-cohomology
  of a compactification. In dimension two, `KatoSaito.Surface.reciprocity`
  and `KatoSaito.Surface.curveEquiv` give the latter comparison under the
  hypotheses of the arithmetic surface theorem.
-/
