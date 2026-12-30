/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveTameness
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalDensity
public import Nyll.EtaleFundamentalGroups.CoveringData.PointAssignment

/-! # Kerz–Schmidt covering data on separated schemes of finite type over the integers

Both the curve subgroups and the point subgroups are retained. Splitting tests
on all extensions suffice to reconstruct this data, including at singular points
with more than one branch. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [QuasiCompact p] [IsSeparated p]

/-- The subgroup presentation of a covering datum. Compatibility is checked
at all finite-field points of the normalization and along every path. -/
structure CoveringData where
  /-- Consistent point subgroups, including on residue extensions. -/
  points : PointAssignment X
  /-- A finite Galois quotient on every normalized closed integral curve. -/
  curve : ∀ C : ClosedCurve p, OpenNormalSubgroup π₁ᵉᵗ(C.model.generic)
  /-- Equality of the pullbacks to the residue field on each branch. -/
  compat : ∀ (C : ClosedCurve p) {F : Type u} [Field F] [Finite F]
    (x : Spec (.of F) ⟶ C.normalized) (s : fiber ((ξ₀ F) ≫ x) ≅ fiber C.model.generic),
      coverSubgroup (curve C) x (ξ₀ F) s = points.point (x ≫ C.inclusion)

/-- The splitting presentation of a covering datum. -/
structure IsCoveringDatum (D : SplittingRule X) : Prop where
  /-- The tests at each point are induced by an open subgroup. -/
  points : D.HasPoints
  /-- On each curve the tests arise from an actual finite Galois quotient. -/
  curves : ∀ C : ClosedCurve p, (D.pull C.inclusion).Effective C.model.generic

variable {p} {D : SplittingRule X}

namespace IsCoveringDatum

variable (h : IsCoveringDatum p D)

/-- The curve subgroup determined by the splitting tests. -/
def curve (C : ClosedCurve p) : OpenNormalSubgroup π₁ᵉᵗ(C.model.generic) :=
  (h.curves C).choose

theorem fits_curve (C : ClosedCurve p) : (D.pull C.inclusion).Fits (h.curve C) :=
  (h.curves C).choose_spec

/-- Recover the subgroups from splitting tests. -/
def data : CoveringData p where
  points := SplittingRule.HasPoints.assignment h.points
  curve := h.curve
  compat C {_} _ _ x s :=
    SplittingRule.HasPoints.compat h.points C.inclusion (h.fits_curve C) x s

end IsCoveringDatum

namespace CoveringData

variable (A : CoveringData p)

theorem fits_curve (C : ClosedCurve p) :
    (A.points.rule.pull C.inclusion).Fits (A.curve C) :=
  A.points.fits_of_compat C.inclusion (A.compat C)

theorem isDatum : IsCoveringDatum p A.points.rule :=
  ⟨A.points.hasPoints, fun C => ⟨_, A.fits_curve C⟩⟩

@[ext]
theorem ext {A B : CoveringData p} (he : A.points = B.points) : A = B := by
  have hcurves : A.curve = B.curve := by
    funext C
    have ha : (A.points.rule.pull C.inclusion).Fits (A.curve C) := A.fits_curve C
    rw [he] at ha
    exact ha.unique (dense_fieldFrobeniusElements_normal C.base _) (B.fits_curve C)
  cases A
  cases B
  congr

variable [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} (N : OpenNormalSubgroup π₁ᵉᵗ(z))

/-- Both families of subgroups are inverse images of the same subgroup. -/
def Realizes : Prop :=
  (∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X)
    (s : fiber ((ξ₀ F) ≫ x) ≅ fiber z), coverSubgroup N x (ξ₀ F) s = A.points.point x) ∧
  ∀ (C : ClosedCurve p) (s : fiber (C.model.generic ≫ C.inclusion) ≅ fiber z),
    coverSubgroup N C.inclusion C.model.generic s = A.curve C

theorem realizes_iff_fits : A.Realizes N ↔ A.points.rule.Fits N := by
  constructor
  · intro h
    apply (SplittingRule.fits_iff_points A.points.hasPoints).mpr
    intro F _ _ x s
    rw [A.points.atPoint_rule]
    exact h.1 x s
  · intro h
    constructor
    · intro F _ _ x s
      exact (h.atPoint A.points.hasPoints x s).trans (A.points.atPoint_rule x)
    · intro C s
      exact SplittingRule.Fits.unique (h.pull C.inclusion _ s)
        (dense_fieldFrobeniusElements_normal C.base _) (A.fits_curve C)

/-- Lemma 3.1(i), valid in both characteristics. -/
theorem unique [LocallyOfFiniteType p] [IsNormal X] (M : OpenNormalSubgroup π₁ᵉᵗ(z))
    (hN : A.Realizes N) (hM : A.Realizes M) : N = M :=
  SplittingRule.Fits.unique ((A.realizes_iff_fits N).mp hN)
    (dense_fieldFrobeniusElements_normal p z) ((A.realizes_iff_fits M).mp hM)

end CoveringData

/-- The two presentations are mutually inverse. -/
def coveringDataEquiv (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    [QuasiCompact p] [IsSeparated p] :
    CoveringData p ≃ {D : SplittingRule X // IsCoveringDatum p D} where
  toFun A := ⟨A.points.rule, A.isDatum⟩
  invFun D := D.property.data
  left_inv A := CoveringData.ext (PointAssignment.ext fun x => A.points.atPoint_rule x)
  right_inv D := Subtype.ext (SplittingRule.HasPoints.rule_assignment D.property.points)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
