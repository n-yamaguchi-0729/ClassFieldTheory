/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.PrincipalBoundary

/-! # Ordinary zero-cycles from the relatively tame class group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X Y R : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

theorem CurveModel.principal_le_boundary {T : Scheme.{u}} (m : CurveModel T) (f : T ⟶ R) :
    m.principal f ≤ m.boundary := by
  cases m with
  | vertical v c => exact (curveWild_le_curveUnits c).trans (curveUnits_le_curveBoundary c)
  | horizontal K j => exact Arithmetic.relativeUnits_le_boundaryClasses K j f

theorem relativeWild_le_boundary : relativeWild p g ≤ boundary p := by
  apply (relativeWild_le_iff p g _).mpr
  intro C a ha
  exact fromCurve_mem_boundary p C (C.model.principal_le_boundary _ ha)

local notation "Q" => relativeQuotient p g
local notation "A" => RelativeClasses p g

/-- Projection from the relatively tame group to ordinary zero-cycles. -/
def relativeToChow : A →+ IntegerChowZero p :=
  QuotientAddGroup.lift (relativeWild p g) (toChowZero p)
    (by rw [toChowZero_ker]; exact relativeWild_le_boundary p g)

@[simp]
theorem relativeToChow_mk (a : Classes p) :
    relativeToChow p g (Q a) = toChowZero p a := rfl

theorem relativeToChow_surjective : Function.Surjective (relativeToChow p g) := by
  intro b
  obtain ⟨a, rfl⟩ := toChowZero_surjective p b
  exact ⟨Q a, rfl⟩

theorem relativeToChow_ker :
    (relativeToChow p g).ker = (boundary p).map Q := by
  ext b
  obtain ⟨a, rfl⟩ := surjective_relativeQuotient p g b
  constructor
  · intro ha
    rw [AddMonoidHom.mem_ker, relativeToChow_mk, ← AddMonoidHom.mem_ker,
      toChowZero_ker] at ha
    exact ⟨a, ha, rfl⟩
  · rintro ⟨t, ht, he⟩
    rw [← he, AddMonoidHom.mem_ker, relativeToChow_mk, ← AddMonoidHom.mem_ker,
      toChowZero_ker]
    exact ht

/-- The usual Chow group can be recovered in either system of coordinates. -/
def relativeChowEquiv : (A ⧸ (boundary p).map Q) ≃+ IntegerChowZero p :=
  QuotientAddGroup.liftEquiv _ (φ := relativeToChow p g)
    (relativeToChow_surjective p g) (relativeToChow_ker p g).symm

@[simp]
theorem relativeChowEquiv_mk (a : Classes p) :
    relativeChowEquiv p g (QuotientAddGroup.mk (Q a)) = toChowZero p a := rfl

@[simp]
theorem relativeChowEquiv_symm_classOf (a : ZeroCycle X) :
    (relativeChowEquiv p g).symm (IntegerChowZero.classOf p a) =
      QuotientAddGroup.mk (Q (cycles p a)) := by
  apply (relativeChowEquiv p g).injective
  rw [AddEquiv.apply_symm_apply, relativeChowEquiv_mk, toChowZero_cycles]

theorem relativeToChow_push (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f] (h : f ≫ q = p) (b : Y ⟶ R) (hR : HasNumberModel R)
    (a : RelativeClasses p (f ≫ b)) :
    relativeToChow q b (relativePush p q f b hR a) =
      IntegerChowZero.push p q f h (relativeToChow p (f ≫ b) a) := by
  obtain ⟨x, rfl⟩ := surjective_relativeQuotient p (f ≫ b) a
  rw [relativePush_mk, relativeToChow_mk, relativeToChow_mk, toChowZero_push p q f h]

theorem relativeToChow_norm (hR : HasNumberModel R) (W : FiniteEtale X) :
    (relativeNorm p g hR W).map (relativeToChow p g) = chowNorm p W := by
  have he : (relativeToChow p g).comp Q = toChowZero p :=
    AddMonoidHom.ext (relativeToChow_mk p g)
  rw [relativeNorm_eq, AddSubgroup.map_map, he]
  exact toChowZero_norm p W

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
