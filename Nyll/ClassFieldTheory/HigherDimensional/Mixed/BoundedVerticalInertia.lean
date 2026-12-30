/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataRelativeTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedDatum
public import Nyll.EtaleFundamentalGroups.CoveringData.TameBound
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Tame vertical curves admit a common prime-to-characteristic inertia bound -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

attribute [local instance] IsVariety.toIsIntegral

variable {X : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] {D : SplittingRule X}
    {k : Type u} [Field k] [Finite k] {R : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q] [QuasiCompact q]
    (g : X ⟶ R) {B : ℕ} (h : BoundedDatum p D B)
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d] (hg : g ≫ d = q)

include hg h in
omit [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] in
/-- For a vertical curve every point at infinity has centre on the base,
so tameness supplies the needed bound at every point of a completion. -/
theorem BoundedDatum.inertia_on_normalization (ht : TameDatumOver q g D)
    (C : Wiesend.ClosedCurve q) (hv : (Set.range (C.inclusion ≫ g)).Subsingleton) :
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (r : Y ⟶ Spec (.of k)) (_ : IsProper r)
      (j : C.normalized ⟶ Y) (_ : IsOpenImmersion j),
        (D.pull C.inclusion).InertiaBound j B (ordCompl[ringChar k] B.factorial) := by
  have := smoothOfRelativeDimension_one_of_isCurve k d
  obtain ⟨Y, r, j, b, _, _, _, _, hj, hb⟩ :=
    exists_vertical_curve_completion C.base d (C.inclusion ≫ g)
      (by rw [Category.assoc, hg, C.inclusion_base]) hv
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have : IsProper (b ≫ d ≫ t) := by
    rw [specULiftZIsTerminal.hom_ext (b ≫ d ≫ t) (r ≫ t)]
    infer_instance
  have := IsProper.of_comp b (d ≫ t)
  let y := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
  let m := (exists_curveModel (C.inclusion ≫ p)
    (IsCurve.topologicalKrullDim_eq_one (f := C.base))).some
  obtain ⟨N, hn, hnB⟩ := h.bounded_test m C.inclusion y
  refine ⟨Y, inferInstance, r, inferInstance, j, inferInstance, ?_⟩
  have := Smooth.isNormalIntegral_of_isIntegral C.base
  apply hn.inertiaBound_of_tame r hnB
  intro x hx
  let T : RelativeBoundary q g := ⟨C, Y, r, j, hj, b, hb, x, hx⟩
  exact ht T N hn

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
