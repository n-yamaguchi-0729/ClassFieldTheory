/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveChow
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeClasses
public import Nyll.ProCGroups.Abelian.QuotientTransport

/-! # From tame classes on an arithmetic curve to the classical narrow ray group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian RayClass

section Curve

variable {X R : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] (g : X ⟶ R) (m : CurveModel X)

theorem curveEquiv_mem_principal_iff (hR : HasNumberModel R) (a : Classes p) :
    curveEquiv p m a ∈ m.principal g ↔ a ∈ relativeWild p g := by
  constructor
  · intro ha
    have h := fromTest_mem_relativeWild p g hR m (𝟙 X)
      (a := curveEquiv p m a) (by rwa [Category.id_comp])
    rwa [← curveEquiv_symm, ContinuousAddEquiv.symm_apply_apply] at h
  · have he : relativeWild p g ≤
        (m.principal g).comap (curveEquiv p m).toAddEquiv.toAddMonoidHom := by
      apply (relativeWild_le_iff p g _).mpr
      intro B b hb
      change curveEquiv p m (fromCurve p B b) ∈ m.principal g
      rw [curveEquiv_fromCurve]
      have := m.jacobson
      have := surjective_of_finite_curves B.inclusion B.model.dimension m.dimension
      exact B.model.principal_le_comap_push m B.inclusion hR g hb
    exact fun ha => he ha

/-- The relative quotient commutes with passing to a model. -/
def curveRelativeEquiv (hR : HasNumberModel R) :
    RelativeClasses p g ≃ₜ+ (m.Group ⧸ m.principal g) :=
  quotientTransport (curveEquiv p m) _ _ (curveEquiv_mem_principal_iff p g m hR)

@[simp]
theorem curveRelativeEquiv_mk (hR : HasNumberModel R) (a : Classes p) :
    curveRelativeEquiv p g m hR (relativeQuotient p g a) =
      QuotientAddGroup.mk (curveEquiv p m a) := rfl

end Curve

variable (K : Type u) [Field K] [NumberField K]
    {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "C" => Arithmetic.Classes K U
local notation "H" => Arithmetic.wildUnits K U
local notation "N" => Arithmetic.tameModulus K U (Arithmetic.finite_missing_places K j)
local notation "D" => AddSubgroup.connectedComponentOfZero (TameClasses p)
local notation "q" => relativeQuotient p p

/-- All horizontal tame classes, before quotienting by the connected component. -/
def horizontalTameEquiv : TameClasses p ≃ₜ+ Additive (C ⧸ H) :=
  quotientTransport (horizontalEquiv K j p) _ (H).toAddSubgroup (fun a => by
    have he := curveEquiv_mem_principal_iff p p (.horizontal K j) hasNumberModel_integer a
    change horizontalEquiv K j p a ∈ (Arithmetic.relativeUnits K j p).toAddSubgroup ↔ _ at he
    rwa [Arithmetic.relativeUnits_terminal] at he)

@[simp]
theorem horizontalTameEquiv_idele (a : IdeleClassGroup K) :
    horizontalTameEquiv K j p (q (fromNumberIdeleClass K j p a)) =
      Additive.ofMul (QuotientGroup.mk (Arithmetic.fromIdeleClass K U a)) := by
  change Additive.ofMul (QuotientGroup.mk' H ((horizontalEquiv K j p)
    ((horizontalEquiv K j p).symm _)).toMul) = _
  rw [ContinuousAddEquiv.apply_symm_apply]
  rfl

/-- Modulo the component we obtain the classical reduced narrow ray group. -/
def horizontalTameRayEquiv : (TameClasses p ⧸ D) ≃ₜ+ Additive (RayClassGroup N) :=
  let e := Arithmetic.tameRayEquiv K U (Arithmetic.finite_missing_places K j)
  (componentTransport (horizontalTameEquiv K j p)).trans
    ⟨e.toMulEquiv.toAdditive, e.continuous, e.symm.continuous⟩

@[simp]
theorem horizontalTameRayEquiv_idele (a : IdeleClassGroup K) :
    horizontalTameRayEquiv K j p (QuotientAddGroup.mk (q (fromNumberIdeleClass K j p a))) =
      Additive.ofMul (QuotientGroup.mk a) := by
  rw [horizontalTameRayEquiv, ContinuousAddEquiv.trans_apply, componentTransport_mk,
    horizontalTameEquiv_idele]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
