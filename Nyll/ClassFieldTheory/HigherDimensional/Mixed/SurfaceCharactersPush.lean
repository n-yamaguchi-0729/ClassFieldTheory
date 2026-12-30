/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SurfaceCharactersPushFactor

/-! # Finite pushforward on the common-modulus quotients

The inverse image ideal itself suffices for pushforward. Closed points
are counted with their actual residue degrees. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito Stacks.Chow Order RingMilnor Puncture MilnorSupport CurveRestriction

attribute [local instance] isIntegral_integralComponentAt open_cycle_jacobson normalized_jacobson

variable {X Y : Scheme.{u}} {U : X.Opens} (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

section Pullback

variable (f : Y ⟶ X) (I : Modulus U)

/-- The ideal pulled back to the inverse image compactification. -/
def pullModulus : Modulus (f ⁻¹ᵁ U) :=
  ⟨I.val.comap f, (isModulus_iff _ _).mpr <| by
    intro y hy
    rw [Scheme.IdealSheafData.support_comap]
    exact (isModulus_iff U _).mp I.property (f y) hy⟩

theorem pullModulus_val : (pullModulus f I).val = I.val.comap f := rfl

theorem pullModulus_support (hI : I.val.support = U.compl) :
    (pullModulus f I).val.support = (f ⁻¹ᵁ U).compl := by
  rw [pullModulus_val, Scheme.IdealSheafData.support_comap, hI]
  rfl

theorem pullModulus_mono : Monotone (pullModulus (U := U) f) :=
  fun _ _ h => Scheme.IdealSheafData.comap_mono f h

end Pullback

variable [IsNoetherian X] [JacobsonSpace X] [IsNoetherian Y] [JacobsonSpace Y]
    (f : Y ⟶ X) [IsFinite f]
    (qY : Y ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper qY]
    (pY : (f ⁻¹ᵁ U).toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY]
    (I : Modulus U)

local notation "M" => (modulusSystem q p)
local notation "Q" => (modulusFamily q p)
local notation "MY" => (modulusSystem qY pY)
local notation "QY" => (modulusFamily qY pY)
local notation "a" => OrderDual.toDual I
local notation "b" => OrderDual.toDual (pullModulus f I)

theorem push_modulusRelations :
    (modulusRelations qY pY (pullModulus f I)).map (ZeroCycle.push (f ∣_ U)) ≤
      modulusRelations q p I := by
  rw [modulusRelations_eq_finiteCurveRelations, AddSubgroup.map_iSup]
  apply iSup_le
  intro C
  let r := CurveRestriction.ofFinite qY C.inclusion C.model
  have := extension_isFinite qY C r
  rw [pullModulus_val, push_finiteCurveRelations]
  exact finiteCurveRelations_le_modulusRelations q p I (r.extension ≫ f)
    r.completion_height (extension_genericPoint_mem C r)

theorem modulusPush_ker_le :
    ((QY).map (b)).ker ≤ (((Q).map (a)).comp (ZeroCycle.push (f ∣_ U))).ker := by
  rw [modulusFamily_ker, ← AddMonoidHom.comap_ker, modulusFamily_ker]
  exact AddSubgroup.map_le_iff_le_comap.mp (push_modulusRelations q p f qY pY I)

/-- The proper pushforward for the inverse image modulus. -/
def modulusPush : (MY).X (b) →+ (M).X (a) :=
  ((QY).map (b)).liftOfSurjective (modulusFamily_surjective qY pY (b))
    ⟨((Q).map (a)).comp (ZeroCycle.push (f ∣_ U)), modulusPush_ker_le q p f qY pY I⟩

theorem modulusPush_cycle (z : ZeroCycle (f ⁻¹ᵁ U).toScheme) :
    modulusPush q p f qY pY I ((QY).map (b) z) = (Q).map (a) (ZeroCycle.push (f ∣_ U) z) :=
  ((QY).map (b)).liftOfRightInverse_comp_apply _ _
    ⟨((Q).map (a)).comp (ZeroCycle.push (f ∣_ U)), modulusPush_ker_le q p f qY pY I⟩ z

theorem modulusPush_point (z : closedPoints (f ⁻¹ᵁ U).toScheme) :
    modulusPush q p f qY pY I ((QY).map (b) (ZeroCycle.point z)) =
      (f ∣_ U).residueDegree z.val •
        (Q).map (a) (ZeroCycle.point ((f ∣_ U).onClosedPoints z)) := by
  rw [modulusPush_cycle, ZeroCycle.push_point, map_nsmul]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
