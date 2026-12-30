/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersLimitOpen

/-! # Functoriality and compatibility with the maps on compactifications -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich
open ProCGroups.Abelian ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] open_cycle_jacobson instAddCommGroupAddInverseLimit
attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable {V : Y.Opens}
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : V.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]

local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)

variable [JacobsonSpace X] (g : V.toScheme ⟶ U.toScheme) [IsFinite g]
    (hc : (modulusFamily qY pY).Cofinal)

theorem modulusOpenPush_id (hx : (modulusFamily q p).Cofinal) :
    modulusOpenPush q p q p (𝟙 U.toScheme) hx = ContinuousAddMonoidHom.id _ := by
  symm
  apply modulusOpenPush_unique
  intro a
  rw [ZeroCycle.push_id, AddMonoidHom.id_apply]
  rfl

section SecondMap

variable {Z : Scheme.{u}} {W : Z.Opens} [JacobsonSpace Y]
    (qZ : Z ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qZ]
    (pZ : W.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pZ] [QuasiCompact pZ] [IsSeparated pZ]
    (k : W.toScheme ⟶ V.toScheme) [IsFinite k]
    (hz : (modulusFamily qZ pZ).Cofinal)

theorem modulusOpenPush_comp :
    modulusOpenPush q p qZ pZ (k ≫ g) hz =
      (modulusOpenPush q p qY pY g hc).comp (modulusOpenPush qY pY qZ pZ k hz) := by
  symm
  apply modulusOpenPush_unique
  intro a
  rw [ContinuousAddMonoidHom.coe_comp, Function.comp_apply, modulusOpenPush_classOf,
    modulusOpenPush_classOf, ZeroCycle.push_comp, AddMonoidHom.comp_apply]

end SecondMap

theorem modulusOpenPushStage_natural {I I' : Modulus U} {J J' : Modulus V}
    (h : (modulusRelations qY pY J).map (ZeroCycle.push g) ≤ modulusRelations q p I)
    (h' : (modulusRelations qY pY J').map (ZeroCycle.push g) ≤ modulusRelations q p I')
    (u : I ≤ I') (v : J ≤ J') (a : (MY).X (OrderDual.toDual J)) :
    modulusOpenPushStage q p qY pY g h' (modulusTransition qY pY v a) =
      modulusTransition q p u (modulusOpenPushStage q p qY pY g h a) := by
  obtain ⟨z, rfl⟩ := modulusFamily_surjective qY pY (OrderDual.toDual J) a
  rw [modulusTransition_cycle, modulusOpenPushStage_cycle, modulusOpenPushStage_cycle,
    modulusTransition_cycle]

section Compactification

variable [IsNoetherian X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (r : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType r] [QuasiCompact r] [IsSeparated r]

theorem modulusOpenPushStage_restrict (I : Modulus U) :
    modulusOpenPushStage q p qY r (f ∣_ U) (push_modulusRelations q p f qY r I) =
      modulusPush q p f qY r I := by
  apply DFunLike.ext
  intro a
  obtain ⟨z, rfl⟩ := modulusFamily_surjective qY r _ a
  rw [modulusOpenPushStage_cycle, modulusPush_cycle]

theorem modulusOpenPush_restrict (hr : (modulusFamily qY r).Cofinal) :
    modulusOpenPush q p qY r (f ∣_ U) hr = modulusLimitPush q p f qY r :=
  (modulusOpenPush_unique q p qY r (f ∣_ U) hr _ (modulusLimitPush_classOf q p f qY r)).symm

theorem modulusLimitPush_id :
    @modulusLimitPush X X U q _ p _ _ _ _ _ _ _ (𝟙 X) _ q _ p
      (inferInstanceAs (LocallyOfFiniteType p)) (inferInstanceAs (QuasiCompact p))
      (inferInstanceAs (IsSeparated p)) = ContinuousAddMonoidHom.id (M).inverseLimit := by
  have : T2Space (M).inverseLimit := (M).t2Space_inverseLimit
  apply modulusLimit_hom_ext q p
  intro a
  have h := @modulusLimitPush_classOf X X U q _ p _ _ _ _ _ _ _ (𝟙 X) _ q _ p
    (inferInstanceAs (LocallyOfFiniteType p)) (inferInstanceAs (QuasiCompact p))
    (inferInstanceAs (IsSeparated p)) a
  simp only [morphismRestrict_id] at h
  refine h.trans (congrArg (Q).classOf ?_)
  exact DFunLike.congr_fun ZeroCycle.push_id a

variable {Z : Scheme.{u}} [IsNoetherian Z] [JacobsonSpace Z]
    (k : Z ⟶ Y) [IsFinite k]
    (qZ : Z ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qZ]
    (pZ : ((k ≫ f) ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pZ] [QuasiCompact pZ] [IsSeparated pZ]

theorem modulusLimitPush_comp :
    modulusLimitPush q p (k ≫ f) qZ pZ =
      (modulusLimitPush q p f qY r).comp
        (@modulusLimitPush Y Z (f ⁻¹ᵁ U) qY _ r _ _ _ _ _ _ _ k _ qZ _ pZ
          (inferInstanceAs (LocallyOfFiniteType pZ)) (inferInstanceAs (QuasiCompact pZ))
          (inferInstanceAs (IsSeparated pZ))) := by
  have : T2Space (M).inverseLimit := (M).t2Space_inverseLimit
  apply modulusLimit_hom_ext qZ pZ
  intro a
  have h := @modulusLimitPush_classOf Y Z (f ⁻¹ᵁ U) qY _ r _ _ _ _ _ _ _ k _ qZ _ pZ
    (inferInstanceAs (LocallyOfFiniteType pZ)) (inferInstanceAs (QuasiCompact pZ))
    (inferInstanceAs (IsSeparated pZ)) a
  refine (modulusLimitPush_classOf q p (k ≫ f) qZ pZ a).trans ?_
  refine Eq.trans ?_ (congrArg (modulusLimitPush q p f qY r) h.symm)
  rw [modulusLimitPush_classOf]
  apply congrArg (Q).classOf
  simp only [morphismRestrict_comp]
  exact DFunLike.congr_fun (ZeroCycle.push_comp (k ∣_ (f ⁻¹ᵁ U)) (f ∣_ U)) a

end Compactification

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
