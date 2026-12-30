/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ClosedCurve
public import Nyll.SchemeTheory.Morphisms.ArithmeticCurveModel
public import Nyll.AlgebraicCurves.Models.Construction.SmoothNormalization
public import Mathlib.FieldTheory.Perfect

/-! # Arithmetic and geometric models of normalized closed curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

/-- The fibre over a closed prime has a canonical ground field. -/
def PrimeField (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) : Type u :=
  (Spec (.of (ULift.{u} ℤ))).residueField v.val

instance (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) : Field (PrimeField v) :=
  inferInstanceAs (Field ((Spec (.of (ULift.{u} ℤ))).residueField v.val))

instance (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) : Finite (PrimeField v) :=
  Scheme.Hom.arithmetic_finite_residueField (𝟙 _) v

/-- Both smooth finite-field curves and opens in number rings occur,
without excluding real or complex places in the latter case. -/
inductive CurveModel (T : Scheme.{u}) : Type (u + 1)
  /-- A normalized component lying over a closed prime. -/
  | vertical (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) (c : T ⟶ Spec (.of (PrimeField v)))
      [curve : IsCurve (PrimeField v) c] [smooth : SmoothOfRelativeDimension 1 c]
  /-- A normalized curve dominating the integer base. -/
  | horizontal (K : Type u) [field : Field K] [number : NumberField K]
      (j : T ⟶ Spec (.of (𝓞 K))) [immersion : IsOpenImmersion j]

variable {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p]

include p in
theorem exists_curveModel [IsNormal X] (hd : topologicalKrullDim X = 1) :
    Nonempty (CurveModel X) := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · let v : closedPoints (Spec (.of (ULift.{u} ℤ))) := ⟨_, hc⟩
    obtain ⟨c₀, he⟩ := p.exists_factor_residue_of_closed_generic hc
    let c : X ⟶ Spec (.of (PrimeField v)) := c₀
    let g : Spec (.of (PrimeField v)) ⟶ Spec (.of (ULift.{u} ℤ)) :=
      (Spec (.of (ULift.{u} ℤ))).fromSpecResidueField v.val
    have : IsClosedImmersion g := isClosed_singleton_iff_isClosedImmersion.mp hc
    have : IsSeparated (c ≫ g) := he.symm ▸ (inferInstance : IsSeparated p)
    have : QuasiCompact (c ≫ g) := he.symm ▸ (inferInstance : QuasiCompact p)
    have : LocallyOfFiniteType (c ≫ g) := he.symm ▸ (inferInstance : LocallyOfFiniteType p)
    have : IsSeparated c := IsSeparated.of_comp c g
    have : QuasiCompact c := QuasiCompact.of_comp c g
    have : LocallyOfFiniteType c := locallyOfFiniteType_of_comp c g
    have : IsCurve (PrimeField v) c :=
      { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hd }
    have : SmoothOfRelativeDimension 1 c := smooth_curve_of_normal (k := PrimeField v) c hd
    exact ⟨.vertical v c⟩
  · obtain ⟨K, _, _, j, _⟩ := p.exists_horizontal_open hd.le hc
    exact ⟨.horizontal K j⟩

variable {p}

/-- Choose a single representative for the countable presentation.
The curve itself is always the normalization of the closed subscheme. -/
def ClosedCurve.model (C : ClosedCurve p) : CurveModel C.normalized :=
  Classical.choice (exists_curveModel C.base C.dimension_normalized)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
