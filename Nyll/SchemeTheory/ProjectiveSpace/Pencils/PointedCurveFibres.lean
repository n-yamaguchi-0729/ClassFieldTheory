/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.Perfect
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibration
public import Nyll.SchemeTheory.Morphisms.SmoothCurve
import Nyll.SchemeTheory.Morphisms.ResidueFieldPoint
import Nyll.SchemeTheory.FiniteEtale.Algebra.FiniteGeometricallyReducedEtale
import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # The pointed curves in a family, including the generic fibre -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.PointedCurveFibration

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p)

/-- The parameter scheme is an integral affine curve. -/
theorem baseCurve : IsCurve k F.toBase := by
  have := F.affine
  have := F.integralBase
  have := F.smoothBase
  exact SmoothOfRelativeDimension.isCurve F.toBase

/-- Each geometric fibre of a pointed pencil is connected. -/
theorem connectedFibres : GeometricallyConnected F.π := by
  have := F.fibres
  exact geometricallyConnected_of_geometricallyIrreducible F.π

/-- The fibre over any point is a smooth proper geometrically integral
curve over the residue field. Its marked point is induced by the section. -/
theorem fibre (w : F.W) :
    let q := F.π.fiberToSpecResidueField w
    GeometricallyIntegral q ∧ IsProper q ∧ SmoothOfRelativeDimension 1 q ∧
      IsCurve (F.W.residueField w) q ∧
      ∃ a : Spec (F.W.residueField w) ⟶ F.π.fiber w, a ≫ q = 𝟙 _ ∧
        a ≫ F.π.fiberι w = F.W.fromSpecResidueField w ≫ F.σ := by
  intro q
  let t := F.W.fromSpecResidueField w
  have : IsProper F.π := isProper_of_isProjectiveMorphism F.π F.projective
  have := F.fibres
  have := F.smooth
  have : GeometricallyIntegral q := inferInstanceAs (GeometricallyIntegral (pullback.snd F.π t))
  have : IsProper q := inferInstanceAs (IsProper (pullback.snd F.π t))
  have hq : SmoothOfRelativeDimension 1 q :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd F.π t))
  have : IsIntegral (F.π.fiber w) := GeometricallyIntegral.isIntegral_of_subsingleton q
  let a : Spec (F.W.residueField w) ⟶ F.π.fiber w :=
    pullback.lift (t ≫ F.σ) (𝟙 _)
      (by rw [Category.assoc, F.section_comp, Category.comp_id, Category.id_comp])
  have hc : IsCurve (F.W.residueField w) q :=
    @SmoothOfRelativeDimension.isCurve (F.W.residueField w) _ (F.π.fiber w) inferInstance q
      (inferInstanceAs (IsSeparated q)) (inferInstanceAs (QuasiCompact q)) hq
  exact ⟨inferInstance, inferInstance, hq, hc, a, pullback.lift_snd _ _ _,
    pullback.lift_fst _ _ _⟩

/-- A closed fibre is a finite curve on the original surface over the
ground field. Over a perfect ground field the curve is smooth as well. -/
theorem closedFibre [PerfectField k] (w : closedPoints F.W) :
    let i := F.π.fiberι w.val ≫ F.i
    IsFinite i ∧ IsCurve k (i ≫ p) ∧ IsProper (i ≫ p) ∧
      SmoothOfRelativeDimension 1 (i ≫ p) := by
  intro i
  let E := (F.W.residueField w.val : Type u)
  let t := F.W.fromSpecResidueField w.val
  let b := t ≫ F.toBase
  let q := F.π.fiberToSpecResidueField w.val
  let : Algebra k E := Scheme.pointResidueAlgebra F.toBase w.val
  have := F.smoothBase
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 F.toBase
  have : Module.Finite k E := Scheme.pointResidueAlgebra_finite F.toBase w.val w.property
  have hb : Spec.map (CommRingCat.ofHom (algebraMap k E)) = b :=
    Scheme.pointResidueAlgebra_specMap F.toBase w.val
  have : IsFinite b := by
    rw [← hb]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Etale b := by
    rw [← hb, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr
      (Algebra.etale_of_finite_of_isReduced_of_perfectField k E)
  have hi : i ≫ p = q ≫ b := by
    change (pullback.fst F.π t ≫ F.i) ≫ p = (pullback.snd F.π t) ≫ t ≫ F.toBase
    rw [Category.assoc, F.comm, ← Category.assoc, pullback.condition, Category.assoc]
  let j := pullback.lift i q hi
  have : IsClosedImmersion j :=
    isClosedImmersion_lift_baseChange p F.toBase F.i F.π F.comm F.closed_embedding t
  have hfin : IsFinite i := by
    have he : j ≫ pullback.fst p b = i := pullback.lift_fst _ _ _
    rw [← he]
    infer_instance
  obtain ⟨_, proper, smooth, curve, _⟩ := F.fibre w.val
  have : IsIntegral (F.π.fiber w.val) := curve.toIsVariety.toIsIntegral
  have : SmoothOfRelativeDimension 1 (q ≫ b) :=
    inferInstanceAs (SmoothOfRelativeDimension (1 + 0) (q ≫ b))
  rw [hi]
  exact ⟨hfin, SmoothOfRelativeDimension.isCurve (q ≫ b), inferInstance, inferInstance⟩

end AlgebraicGeometry.PointedCurveFibration
