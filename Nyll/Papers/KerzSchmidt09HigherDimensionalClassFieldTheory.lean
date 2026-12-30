/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianLocalNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianNormPolynomial
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianPlace
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianRayNorm
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsReduction
public import Nyll.ClassFieldTheory.HigherDimensional
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianModulusCofinal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormField
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianPlace
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Hilbert
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusRay
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormField
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RayFields
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.TameExponent
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.AffineCongruence
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartDVR
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonHenselian
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CongruenceCohomology
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ConiveauTransition
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveClassicalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.DivisorBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.HorizontalModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorComparison
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorCurveMoving
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.PowerComparison
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCommon
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceCurveEquiv
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormClassification
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceOrder
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceProjection
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushComparison
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushNorm
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfacePushReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundaryExtension
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowExistence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowStructure
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveBranchSum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveCohomologyReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveInterior
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRayLimit
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataAbelian
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataBounded
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEffectivity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianClassification
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCompletion
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCurveComparison
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalReal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalTameArtin
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MainTheorem
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ModulusReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalSurface.Counterexample
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenRelativeCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperData
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChangeBranch
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersChangePoint
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitOpenReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersSum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameFiniteness
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameOverCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.UniformModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalCompactification
public import Nyll.ClassFieldTheory.HigherDimensional.NormIsomorphism
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.BoundaryExtension
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassicalChow
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ContractedCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveCharacters
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveConstantNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayNormImage
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MaximalAbelian
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCurves
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProfiniteCompletion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProjectiveFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperReciprocity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeNormalization
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SurfaceFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameFiniteness
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameRayComparison
public import Nyll.EtaleFundamentalGroups.CoveringData.Exponent
public import Nyll.EtaleFundamentalGroups.CoveringData.Projective
public import Nyll.EtaleFundamentalGroups.Frobenius.Cyclotomic
public import Nyll.EtaleFundamentalGroups.Frobenius.PullbackKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceEmbedding
public import Nyll.EtaleFundamentalGroups.Inertia.AbelianInertiaRoot
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianInertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.HorizontalKernel
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeDescent
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeInertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.SplitHorizontal
public import Nyll.EtaleFundamentalGroups.Tame.Exponent
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.IntegralOrbit
public import Nyll.ProCGroups.Abelian.DirectSumBox
public import Nyll.ProCGroups.Abelian.DirectSumQuotient
public import Nyll.ProCGroups.Abelian.FiniteImageBound
public import Nyll.ProCGroups.Abelian.FiniteTestExtension
public import Nyll.ProCGroups.Abelian.TorsionDetection
public import Nyll.ProCGroups.Profinite.BoundedQuotients
public import Nyll.SchemeTheory.Divisors.PrincipalNeighbourhood
public import Nyll.SchemeTheory.Morphisms.ArithmeticResidueRoots
public import Nyll.SchemeTheory.Morphisms.OpenCurveReduction
public import Nyll.SchemeTheory.Morphisms.ResidueRoots
public import Nyll.SchemeTheory.Nisnevich.DisjointSupports
public import Nyll.SchemeTheory.Nisnevich.DivisorResidue
public import Nyll.SchemeTheory.Nisnevich.Excision
public import Nyll.SchemeTheory.Nisnevich.HenselianConiveau
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLowerComplete
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauOrder
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularThree
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionRange
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupMatching
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupRegular
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresentation
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceRestrictionSymbols
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericTest
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenCurveMap
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFinite
public import Nyll.SchemeTheory.Nisnevich.MilnorMovingRegular
public import Nyll.SchemeTheory.Nisnevich.MilnorMovingSupport
public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchProduct
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchesComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentBranch
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveImageNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurvePrincipal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportHenselianCurve
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenNormalization
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointOrder
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportVanishing
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchQuotient
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCycle
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExtension
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocalChange
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocalMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalDescent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePresentation
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocityDescent
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferBaseNormal
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferBranch
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferQuotient
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferUnit
public import Nyll.SchemeTheory.Nisnevich.OpenSupports
public import Nyll.SchemeTheory.Nisnevich.PunctureChartFiber
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveMoving
public import Nyll.SchemeTheory.Nisnevich.PuncturePairPull
public import Nyll.SchemeTheory.Nisnevich.PunctureProjection
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeBoundary
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedFinite
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedSpecialization
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedZero
public import Nyll.SchemeTheory.Nisnevich.SurfacePoint
public import Nyll.SchemeTheory.Nisnevich.SurfaceRelative
public import Nyll.SchemeTheory.RingTheory.CurveCovers.BoundedQuotients
public import Nyll.SchemeTheory.RingTheory.Etale.KummerFrobenius
public import Nyll.SchemeTheory.RingTheory.RadicalLocalization
public import Nyll.SchemeTheory.RingTheory.SimultaneousParameters
public import Nyll.ValuedFieldTheory.Ramification.LocalField.PositiveUpper

/-!
# Covering data and higher dimensional global class field theory

Numbering follows [Moritz Kerz and Alexander Schmidt,
arXiv:0804.3419v2](https://arxiv.org/abs/0804.3419v2).

## Using the main theorems

Import `Nyll.ClassFieldTheory.HigherDimensional` to use the class field
theory directly. The examples in `audit/KerzSchmidt/Usage.lean` exercise
this import on its own.

* For Theorem 8.1 use `Wiesend.Mixed.arithmetic_reciprocity` and
  `.componentEquiv`. The inverse takes an Artin image to its
  `cycleComponent` and Frobenius to the component of the point.
  Membership in the norm group of a finite abelian cover can be
  tested by lifting a point over its residue field.
* For Theorem 8.2 a `Wiesend.ComponentSequence` supplies
  `.degreeZeroEquiv`, `.arithmeticEquiv` and `.mem_range`. The full
  isomorphism keeps the integer degree. On a smooth proper integral
  scheme `Wiesend.properComponentSequence` supplies the sequence.
* On regular arithmetic opens under the common-modulus hypotheses,
  `Wiesend.Mixed.artin_eq_iff_boundaryPower` uses a single sequence
  of boundary powers. On surfaces `KatoSaito.Surface.changeCompactification`
  transports the cohomological presentation along an isomorphism of
  opens, compatibly with points, finite pushforward and reciprocity.

## Normal schemes and abelian images

* **Theorems 2.7 and 2.8.** `Wiesend.Mixed.finite_tameAbelian` gives
  finiteness in the flat case. `Wiesend.tameAbelian_structure` exhibits
  a topological product of the profinite integers and the finite
  kernel of the degree map in the finite field case.
* **Theorem 2.9.** `Wiesend.Mixed.exists_open_horizontal` and
  `Wiesend.hasOpenCurve_of_proper_family` give open abelian images
  on normalizations of closed curves. Both namespaces contain
  `isOpen_range_tameAbelianMap` for absolute tame quotients and
  `exists_open_relative_horizontal` for the relative case.

## Covering data and descent

`Wiesend.Mixed.CoveringData` gives open normal subgroups at the points
and on all normalized closed curves, with compatibility at every branch.
`Wiesend.Mixed.coveringDataEquiv` reconstructs them uniquely from
splitting tests over all finite extensions. The construction is functorial
for arbitrary morphisms in Sch(ℤ), including those contracting curves.

`Wiesend.Mixed.CoveringData.unique` is Lemma 3.1(i) on normal integral schemes.
`Wiesend.Mixed.IsCoveringDatum.fits_of_open` proves the dense-open test of
Lemma 3.1(ii) on regular schemes using a rational branch through each point.
`Wiesend.Mixed.IsCoveringDatum.realizable_of_open` is Lemma 4.1.
`Wiesend.Mixed.CoveringData.existsUnique_iff_etale` gives Proposition 3.7
and its converse for regular integral schemes in both characteristics.
Neither a bound nor commutativity of the monodromy is needed here.

## The normal case of Lemma 3.1(ii)

In arXiv:0804.3419 the dense-open criterion is stated for connected
normal schemes. `Wiesend.Mixed.NormalSurface.counterexample` disproves
that formulation. The affine surface over the field of three elements
defined by `x⁴ + (z² + y²)² + y⁵ = 0` is normal and integral. At every
branch through its vertex the residue field contains a square root of
`-1`. Consequently the quadratic test at the vertex and the trivial
tests everywhere else form a bounded abelian covering datum. All curve
subgroups are full, yet the datum has no realization. The regular
version above suffices for the realization and reciprocity theorems.

## Relative tameness of covering data

* **Remark 3.3.** `Wiesend.Mixed.CoveringData.IsTame.tameOverCurve` treats
  positive-dimensional schemes. `TameOverCurve.dimension_pos` shows that
  this restriction is necessary for a smooth projection to a curve.
  `CoveringData.IsTame.realization` includes dimension zero by the point test.
* `CoveringData.HasCurveExponent.tameOverCurve` proves the arithmetic
  assertion for arbitrary groups with a common nonzero exponent.
* **Remark 3.4.** `TameOverCurve.of_proper_smooth_generic` supplies the
  required tameness after shrinking the base of a proper family.

## Bounded data

* **Theorem 3.5.** `Wiesend.Mixed.CoveringData.realization` constructs the
  unique realizing open normal subgroup. The bounded case allows arbitrary
  finite monodromy. The abelian case uses the stronger Theorem 5.1.
* **Proposition 3.6.** `Wiesend.Mixed.CoveringData.galois_trivialization`
  gives a connected finite étale Galois cover trivializing the datum.
* `finite_bounded_quotients_of_proper_curve` supplies the finiteness
  needed for uniform trivialization on proper geometric fibres.
  `SplittingRule.InertiaBound` separates the order bound on the
  quotient from the exponent bound on individual inertia groups. For
  tame data in characteristic `p`, extracting roots of order the
  prime-to-`p` part of the factorial suffices.

## Abelian data

* **Remark 3.2.** `Wiesend.Mixed.AbelianDatum.abelian_realization` detects
  commutativity on curves even if the normal integral scheme is singular.
* **Theorem 5.1.** `Wiesend.Mixed.CoveringData.abelian_realization` gives
  a unique abelian realization on every connected regular scheme flat
  over the integers or with data tame over a curve. There is no bound
  on the order or exponent of the local groups. The definition
  `Wiesend.Mixed.TameOverCurve` uses wild inertia on the actual normalized
  curves and permits an étale change of the source.
* `Wiesend.Mixed.CoveringData.abelian_trivialization` gives the abelian
  case of Proposition 3.6. The proof uses curve reciprocity to
  detect kernel membership separately on each curve. It requires no
  compatible choice of identifications of the quotient groups.

* `Mixed.TameOverCurve.of_proper_smooth_generic` proves the automatic
  relative tameness assertion for a proper fibration with smooth generic
  fibre (Remark 3.4), by shrinking the base and using properness.

## Flat arithmetic schemes

* **Theorem 8.1.** `Wiesend.Mixed.arithmetic_class_field_theory` gives the
  exact sequence, quotient topology, pointed norm isomorphism for the
  maximal abelian subcover, and classification of all open subgroups.
  The scheme is connected, regular, separated, flat and of finite type
  over the integers. The dimension is arbitrary.
* `Wiesend.Mixed.Classes` uses normalized horizontal and vertical curves.
  On a horizontal curve `horizontalEquiv` identifies it with the number
  field idèle classes modulo interior units. `geometricEquiv` identifies
  it with the geometric presentation on every scheme over a finite field.
  `horizontalEquiv_norm` and `geometricEquiv_norm` transport norms.
* The arithmetic proof uses marked Hilbert specialization and splitting
  density for interpolation. An étale change produces a proper smooth
  curve family with a section and split boundary on a dense open.
  Primary characters are bounded there after killing the section.
  Extraction of roots and a uniform cover trivialize their restrictions.
  Descent applies across all missing fibres, including the bad primes.
* `Wiesend.Mixed.iso_iff_norm_eq` and `Wiesend.iso_iff_norm_eq` give
  uniqueness of the abelian Galois cover. A choice of fibre points
  determines a unique isomorphism.

## Geometric reciprocity

* **Theorem 8.2.** `HigherDimensionalClassFieldTheory.Wiesend.geometric_reciprocity`
  proves the assertions for smooth connected separated varieties over a
  finite field. The étale neighbourhood is proper over a smooth curve
  and has a nonempty open smooth over that curve. The field need not be
  prime and the fibres need not be geometrically connected.
* The group `Wiesend.Classes` has the quotient topology of §7. The
  presentation first divides out the principal relations on each
  individual curve, then identifies its closed points with their
  pushforwards. `Wiesend.properEquiv` identifies it with the Chow group
  of zero-cycles for proper schemes.
* `Wiesend.ComponentSequence` records the kernel, exactness, surjectivity
  onto the degree cokernel and the topological isomorphism in degree zero.
  `Wiesend.PointedQuotient` specifies the Galois group identification
  by its values on lifts of reciprocity elements.
* The proof obtains the open-image curve and the primary character
  extensions simultaneously by induction in `Wiesend.proper_test`.
  Compactification and normalization introduce purely inseparable
  base changes, removed using Frobenius invariance. The norm index and
  the maximal abelian subcover statements hold without the fibration
  hypothesis by `Wiesend.norm_index` and
  `Wiesend.exists_maximal_abelian_norm_subcover`.

## Tame reciprocity

* `Wiesend.tameCover_iff` gives the curve test using actual tame covers.
  `Wiesend.wildMonodromy_eq` compares their wild kernel with the image of
  principal units. The group `Wiesend.TameClasses` is discrete.
* `Wiesend.TameCover.maximal_subcover` and `Wiesend.TameCover.index` give
  the tame norm quotient and its order bound in every dimension.
* **Theorem 8.3, geometric case.** `Wiesend.tame_geometric_reciprocity`
  proves exactness, finiteness and the isomorphism of the degree kernels,
  identifies the norm quotient for every connected tame cover, and gives
  the norm and index criteria. This holds for all smooth connected
  separated varieties over finite fields.
* `Wiesend.interpolates_of_tame_primary` first treats one prime at a time.
  `Wiesend.exists_prime_support_bound` uses the residue fields at the
  generic points of the boundary and purity to bound the primes for a
  split family with a section. This gives `Wiesend.tame_extension` for
  arbitrary discrete torsion coefficients.
* **Theorem 8.3, arithmetic case.** `Wiesend.Mixed.tame_arithmetic_reciprocity`
  gives the exact topological sequence and the norm correspondence.
  Here the component group is finite. The test for a cover uses
  the positive upper ramification groups of completions of number
  fields and geometric wild inertia on vertical curves.

## Relative tame reciprocity

* **Theorem 8.12, geometric case.** `Wiesend.relative_geometric_reciprocity`
  gives the complete sequence, the topological isomorphism on degree zero
  modulo the component, the norm quotient for a connected relatively tame
  cover, the classification of norm groups and the degree criterion.
* `Wiesend.RelativePlace` records a point of a partial completion of a
  finite curve test at which the map to the base extends.
  `Wiesend.localWildImage_iff` compares the actual wild inertia there
  with the single principal-unit image. `Wiesend.relative_criterion`
  gives both a horizontal curve with open image and extension for
  characteristic-primary characters that kill vertical units.
* `Wiesend.relativeWild_eq_normalized` proves that these relations are
  exactly the principal units at the missing points of the normalized
  closed curves with centre on the base, as in §7.
* **Theorem 8.12, arithmetic case.**
  `Wiesend.Mixed.relative_arithmetic_reciprocity` treats a regular
  connected flat base curve. Only places with a centre on that curve
  enter the relative condition. The result includes the topological
  component isomorphism, classification and norm quotients.

## Henselian and cohomological presentations

* **Kerz, Lemma 10.1** ([arXiv:0711.4485](https://arxiv.org/abs/0711.4485)).
  `Wiesend.Mixed.henselianOpenEquiv` identifies open subgroups, ordered
  by inclusion. `henselianQuotientEquiv` and `henselianCompletionEquiv`
  compare discrete quotients and profinite completions in both directions.
  `henselianHomEquiv` extends continuous homomorphisms to complete
  Hausdorff abelian groups.
* `ArithmeticSequence.henselianProfiniteEquiv` and
  `OpenCorrespondence.profiniteEquiv` give the arithmetic and geometric
  completed reciprocity isomorphisms. Finite morphisms act by the actual
  norms of henselian local coordinates (`henselianReciprocity_push`).
* `KatoSaito.Classes` uses the small Nisnevich site and the relative
  Milnor symbol sheaf. `KatoSaito.powerEquiv` compares its inverse
  limit with the system of powers of the reduced boundary ideal.
  `KatoSaito.congruenceEquiv` identifies the degree-one coefficients
  in cohomology with congruence units. `Wiesend.Arithmetic.modulusRayEquiv`
  identifies the corresponding arithmetic divisor presentation with
  a ray class group.

## Norms, conductors and limits

* `Mixed.henselianNormEquiv` identifies the norm quotients of a connected cover
  before and after completing the local fields. `Mixed.henselian_norm_iff`
  and `Mixed.exists_maximal_abelian_henselian_norm_subcover` describe the covers.
* `Mixed.curveQuotientEquiv` computes discrete quotients using cycles and
  separate congruence conditions on normalized curves. The inverse limit over
  these conditions is computed by `Mixed.ArithmeticSequence.curveLimitEquiv`.
  `Mixed.CycleFamily.injective_iff_cofinal` gives the criterion for a different
  system of discrete groups to separate the same Galois elements.
* `Arithmetic.rayLimitEquiv` identifies the fundamental group after
  abelianization with the ray class limit for a totally imaginary number
  field. `Arithmetic.rayLimitSignQuotientEquiv` retains the real-place correction.
  For function fields, `curveGeometricRayEquiv` gives the degree-zero comparison
  and `henselianCurveRayEquiv_norm` gives compatibility at finite modulus.
* `KatoSaito.divisorClassesEquiv` computes degree-one Nisnevich cohomology
  by the quotient of sections of the divisor sheaf. The comparison is
  compatible with relaxing the modulus.

## Moduli on open arithmetic curves

* `KatoSaito.arithmeticEquiv` identifies the group of divisors modulo a ray
  relation with the first Nisnevich cohomology of the congruence sheaf.
  `rayLimitCohomologyEquiv` identifies the inverse limits.
* `KatoSaito.integerSignReciprocity` accounts for the real places.
  Over a totally imaginary number field, `integerReciprocity` identifies
  the cohomological class group with the abelianized fundamental group.
  `integerReciprocity_symm_frobenius` computes its inverse on Frobenius
  and `integerReciprocity_norm` gives the norm square.
* `KatoSaito.componentCohomologyEquiv` and
  `KatoSaito.henselianCohomologyEquiv` give the two Wiesend presentations.
  `KatoSaito.horizontalCycle_surjective` gives generation at every modulus.
* In higher dimension, `Mixed.ArithmeticSequence.rayCycleEquiv` allows
  separate depths on normalized curves. For a given system of generating
  cycle maps respecting curve relations, `KatoSaito.injective_iff_hasConductors`
  characterizes when global moduli suffice.

## A common modulus in higher dimension

Let the regular integral open be dominant over the integer base, with
function field containing a totally imaginary number field. Choose a
proper arithmetic compactification.

* `Mixed.modulusConditions` restricts one coherent ideal to every normalized
  curve, counting the order of the pullback at each place.
* `Mixed.exists_modulus_norm` proves that a single power of the boundary
  ideal suffices for the norm test of a Galois cover. The exponent is chosen
  before considering any particular curve. This uses a trace estimate on
  finitely many charts and the field factors of the restricted cover.
* `Mixed.finite_modulusQuotient` proves finiteness at each level.
  `Mixed.modulusReciprocity` computes the limit of these cycle quotients.
  `Mixed.componentModulusEquiv` identifies it with the Wiesend group
  modulo its identity component. These quotients are defined by curve
  relations. The separate comparison with relative Milnor cohomology
  requires a calculation of the cycle maps.
* `AlgebraicGeometry.Scheme.Nisnevich.exists_finite_support` and
  `exists_curve_support` control supports in the top two degrees.

## Local cohomology and Milnor residues

* `Scheme.Nisnevich.coniveauEquiv` computes top cohomology as a cokernel
  on a Noetherian scheme, using points with one-dimensional closure and
  closed points (Kerz, *Ideles in higher dimension*, (15)).
  `KatoSaito.classesConiveauEquiv` specializes this to relative Milnor
  coefficients, compatibly with changes of modulus.
* `Scheme.Nisnevich.milnorCongruenceIsoRelative` gives the local presentation
  by symbols with a congruence entry in positive degree.
  `RingMilnor.tameResidueEquiv` computes the quotient by integral symbols
  for a discrete valuation ring, with the uniformizer in the first slot.
* `KatoSaito.Curve.vertical_congruentOne_iff` tests a principal divisor
  germ on the smooth completion in the original function field.

## Smooth curves over finite fields

* `KatoSaito.Curve.rayCohomologyEquiv` compares the first Nisnevich
  cohomology of the relative Milnor sheaf at every modulus with the classical
  ray group. Both directions commute with transition maps.
  `classGroupEquiv`, `rayLimitEquiv`, `wiesendEquiv` and `ideleEquiv`
  identify the inverse limit with the corresponding topological groups.
* `reciprocity_point` computes the image of a closed point.
  `reciprocity_exact` characterizes the image of reciprocity by the
  integral-degree condition. `geometricEquiv` gives a continuous inverse
  on the degree-zero parts.
* `projection_push` and `transition_norm` relate pushforward on the limit
  to norms at finite moduli. `push_ideleClass` compares this with field
  norms. `classicalNormEquiv` gives an isomorphism on norm quotients.
  For proper curves `chowEquiv_push` gives compatibility with Chow groups.
* `Scheme.Nisnevich.milnorGenericEquiv` computes the generic term on an
  integral scheme. For a DVR, `MilnorSupport.pointResidueEquiv` identifies
  the next term with the Milnor group of its residue field.
  `henselianConiveauEquiv` reduces the closed-point calculation on a
  henselian local scheme to the punctured spectrum.

## Cohomology of curves inside an arithmetic scheme

* `Wiesend.Mixed.modulusRelations_eq_curveKernels` computes the relations
  at each ideal from the relative first cohomology of the completed
  normalizations of all closed curves. For a regular integral scheme
  dominant over the integers, `curveCohomologyEquiv` gives a presentation
  by these groups with the identifications of cycles having equal pushforward.
  `curveCohomologyLimitEquiv` is the induced topological equivalence.
* With a totally imaginary subfield of the function field,
  `curveCohomologyReciprocity` identifies this limit with the abelianized
  fundamental group. `respectsCurveRelations_iff_modulus` gives a single
  ideal for each separately continuous map out of zero cycles.

## Cycles in top Nisnevich cohomology

* Given the local degree isomorphisms, `KatoSaito.interiorCycleLimit`
  defines the ambient cycle map by forgetting supports. Generation and
  the kernel have explicit tests on the coniveau differential.
  `modulusInteriorEquiv` compares the two limits when generation and the
  two refinements of the relation filtrations hold.
* In dimension one on a separated normal integral Noetherian Jacobson scheme,
  `curveInteriorCycle_surjective` and `curveInteriorCycle_eq_zero_iff_principal`
  prove generation and characterize all relations on any dense open.
* On a regular local surface `RingMilnor.Surface.exact_residues_cycle`
  proves exactness at the sum of the multiplicative groups of the residue
  fields of prime divisors. For a henselian local ring,
  `Scheme.Nisnevich.surfacePointCohomologyEquiv` identifies the absolute
  top local group with the integers, and `surfaceReducedBranchEquiv`
  computes the relative group using branches and congruences.

## Compatible local degrees and cycle maps

* On a normal curve, `KatoSaito.divisorBoundary_interior` computes the
  connecting map at a single place by its signed order of vanishing.
  `curveInteriorEquiv` presents each relative group by divisors on the open.
  The comparison with idèles holds on cycles at every modulus and on the
  limit, by `Curve.cycle_eq_interiorCycleLimit` and `integerClass_cycles_eq`.
  In both characteristics, `Wiesend.Mixed.CurveRestriction.cycleMap_eq_interior`
  identifies the curve maps used by the common modulus construction.
* On a normal arithmetic surface with regular open, `KatoSaito.Surface.pointDegree`
  gives the local coordinates at the closed points of the open. The coniveau
  differential from a curve at such a point is the order on the integral
  curve, including singular curves, by `interiorCoordinate_of_incident`.
  Away from the curve the coordinate is zero.
* At a two-dimensional henselian regular local Nagata ring,
  `Scheme.Nisnevich.surfaceAdjustedEquiv` describes relative point cohomology
  using congruences on the normalized branches with a conductor correction.
  `surfaceToNormalized_ker` computes the kernel on removing this correction.

## Surface cohomology and reciprocity

* For a regular integral surface of finite type over the integers,
  `KatoSaito.Surface.chowEquiv` identifies the second Nisnevich cohomology
  of the Milnor K₂ sheaf with the zeroth Chow group, on cycle generators in
  both directions. The unit ideal gives the same comparison for the full
  projective limit. For a proper dominant surface, `fullReciprocity`
  identifies this limit with the real-split abelianized fundamental group
  and its inverse sends Frobenius to the closed point class.
* On a regular integral proper arithmetic surface with dense open,
  `interiorCycle_surjective` proves generation at every modulus. The proof
  moves each omitted local contribution along a curve, simultaneously
  preserving the other boundary coordinates. The cycle map respects the
  local curve conditions. For dominant opens, `finite_classes` proves
  finiteness at every stage, and `galois_quotient` and `wiesend_quotient`
  give continuous quotient maps onto the projective limit. With a totally
  imaginary subfield, `curveMap_quotient` compares the compatible quotients
  of first cohomology on the curves to second cohomology on the surface.
* `RingMilnor.Surface.boundaryMap_ker_eq_closure` computes the simultaneous
  Milnor congruence kernel by pairs of a principal unit and an integral
  unit at every boundary valuation. It uses weak approximation of Steinberg
  pairs and holds over arbitrary residue fields. The sum formula for the
  local characters also holds on normal arithmetic surfaces with singular
  points. Descent to point cohomology is characterized by extensions to
  pointed étale charts in `Puncture.hasChartExtensions_iff`.

## The comparison of Kerz §10.2 for arithmetic surfaces

* The finite-stage generation and quotient results above extend to a normal
  integral proper surface with regular integral dense open dominant over
  the integers. The boundary can have singularities. Along a fixed curve,
  a single power of the reduced boundary ideal suffices for vanishing
  of the differential at every omitted point.
* Suppose also that every finite set in the compactification lies in a
  common affine open, as holds in the presence of an ample line bundle.
  The local characters give a homomorphism from relative second cohomology
  to the cycle quotient at the same modulus when its support is the whole
  boundary. The proof uses normalized branches over a pointed étale chart,
  compatibility of norms and pullbacks, and reciprocity on the finite
  normal model. The limit map `KatoSaito.Surface.toCommon` is a continuous
  quotient without a hypothesis on the field of constants.
* If the function field contains a totally imaginary number field,
  `KatoSaito.Surface.reciprocity` is a topological isomorphism with the
  abelianized fundamental group. It takes the class of each closed point
  to arithmetic Frobenius, with `reciprocity_symm_frobenius` for the inverse.
  The isomorphisms `componentEquiv`, `commonEquiv` and `curveEquiv` identify
  this cohomological limit with the Wiesend group modulo its identity
  component, the common-modulus limit, and the limit presented by first
  cohomology on curves. Finite pushforward agrees with reciprocity and
  with both completed and henselian idèles. The finite map of the opens
  does not have to extend to the chosen compactifications.

## Norm groups on surfaces and higher local residues

* The norm groups of connected finite étale covers of a regular open
  dominant over the integers in a normal proper arithmetic surface are
  exactly the open subgroups of its cohomological class group. Under
  the hypotheses of the comparison isomorphism, containment detects
  maps to a connected abelian cover,
  and passage to the maximal abelian subcover preserves the norm group.
  The norm group agrees with the image of finite pushforward whenever
  the source has such a compactification.
* In a regular local surface the flag map into the Gersten cokernel
  is surjective and independent of both parameters in every weight.
  For a Nagata regular local surface this gives exactness in
  weights two and three, and in all weights with finite residue field.
  The weight-three calculation uses the cyclic relation for three
  distinct prime elements, including singular branches.
* The Milnor transfers are compared to the graded norm, with base change
  for simple extensions and generator independence for normal extensions
  of prime degree. The comparison with the projective line uses the
  specified simple transfers, verified for weights zero and one and
  for finite fields in every weight.
* The local coniveau calculation describes punctured germs by the last
  two strata. On a regular local surface it recovers the closed-point
  group from the Milnor group of the residue field in the cases above.
  In codimension three and weight three the two lower strata can be
  expressed by field symbols and their geometric residues.
  In arbitrary dimension regular curve germs are joined by a chain
  of regular surface sections. This yields independence for maps on
  regular curves satisfying the indicated surface relations.
* On a semilocal integral surface a symbol on a locally principal
  section can be moved to the vertical curves meeting it. This uses
  a generator equal to one along the disjoint vertical divisors and
  permits singularities away from the section.

In the local calculations, `LocalConiveau.regularSymbol` constructs a
symbol map at regular points, compatible with residues along regular
branches. Its construction in arbitrary codimension does not assert
bijectivity there. The surface calculations include compatibility of
branches under blowup and moving residues to the inverse image of a
regular curve under the hypotheses of `Moving.exists_residues_over_curve`.

## Change of presentation

* On every proper scheme `Wiesend.properEquiv` and its inverse preserve
  degree and pushforward. `Wiesend.properNormEquiv` compares norm
  quotients. For smooth integral proper schemes
  `Wiesend.isClassFieldTheory_iff_geometricSequence` identifies the
  Kato–Saito statement with the Wiesend exact sequence and
  `Wiesend.proper_isClassFieldTheory` proves it without projectivity.
* On smooth curves `Wiesend.ideleEquiv` is a topological isomorphism
  from global idèle classes modulo interior units. Field norm, Artin
  reciprocity and degree are compatible with the comparison, including
  inseparable finite maps. `Wiesend.classicalNormEquiv` and
  `Wiesend.ideleChowEquiv` give the norm and proper comparisons.
* `Wiesend.tameFibreEquiv_reciprocity` identifies tame reciprocity
  with the ray class Artin map for the reduced boundary. Both the
  source and target comparisons are equivalences.

* `Wiesend.Mixed.geometricTameEquiv` and `geometricTameAbelianEquiv`
  compare the two tame theories on a vertical scheme, compatibly
  with reciprocity even under extension of the constants.

## Arithmetic curves

The namespace `Wiesend.Arithmetic` treats the number field case, including
the actual infinite places. The scheme is a nonempty open of the
spectrum of the ring of integers.

* `localEquiv` relates the local presentation to idèle classes modulo
  interior units. `absoluteArtin_mathlib` fixes the normalization.
  `curveEquiv` identifies the component quotient with the topological
  abelianization of the étale fundamental group at any geometric point.
  `curveReciprocity_point` and `curveReciprocity_unique` characterize
  the map by the arithmetic Frobenius values of the closed points.
* `push_cycles` and `curveReciprocity_push` compare field norms with
  pushforward and the fundamental group map. `normEquiv` and
  `normComparison` give both changes of presentation on norm quotients,
  including the interior unit correction in the ramified case.
* `isOpen_iff_norm` realizes every open subgroup by an actual connected
  finite étale inverse image. `open_finiteIndex`, `normFieldEquiv`
  and `embedding_iff_norm_le` give finite index, the arithmetic Artin
  isomorphism and inclusion reversal.
* `rayFieldEquiv`, `bigHilbertEquiv` and `smallHilbertEquiv` compare
  finite ray levels and the narrow and ordinary ideal class quotients
  with their class fields.
* `Wiesend.Mixed.horizontalTameRayEquiv` and `horizontalTameGaloisEquiv`
  give the narrow ray group with reduced finite boundary and the
  Galois group of its ray field. The inverse takes each Artin element
  to the corresponding class in the tame fundamental group.

## Zero-cycles and unramified reciprocity

* **Theorem 9.1.** `Wiesend.Mixed.integerChowZero_fg` gives finite
  generation for all separated finite type schemes over the integers.
  `integerChowZero_structure` gives the connected case, including
  the rank criterion for the reduction.
* **Theorem 9.2.** `Wiesend.proper_isClassFieldTheory` and
  `Wiesend.Mixed.arithmetic_kato_saito` give the finite field and
  flat cases. Neither requires projectivity. In the flat case
  `arithmeticChowEquiv` takes a closed point to its arithmetic
  Frobenius modulo the closed subgroup generated by real conjugations.
* `Wiesend.Mixed.chowEquiv` identifies the quotient by all local
  boundary groups with the Chow group over the integers. It works
  even for nonproper or singular schemes. `chowNormEquiv` transports
  norm quotients. `exists_chow_cover` realizes subgroups by abelian
  covers split over all real points in the flat regular proper case.
* `Wiesend.Mixed.horizontalClassGroupEquiv` specializes the Chow
  group to the ideal class group. Pushforward becomes ideal norm.
  On the fundamental group side `horizontalRealEquiv_forget` identifies
  the real-split quotient with forgetting the signs in the narrow
  ideal class group.
* `Wiesend.Mixed.relativeChowEquiv` compares relatively tame classes
  modulo the remaining boundary with ordinary zero-cycles.
  `relativeToChow_norm` carries the actual norm images to one another.
  `arithmeticChowEquiv_symm_relative` gives the inverse comparison
  through reciprocity modulo real inertia.
-/
