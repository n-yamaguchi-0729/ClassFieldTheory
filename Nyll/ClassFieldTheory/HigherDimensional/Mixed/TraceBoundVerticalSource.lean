/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FunctionFields.GenericPointNaturality
public import Nyll.SchemeTheory.FiniteEtale.Geometry

/-! # The original generic point in a finite étale fibre

The extension of function fields uses the actual dominant morphism.
The generic point of the covering curve embeds over the generic point
of the base curve, even when the cover is pulled back from a larger scheme. -/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open EtaleFundamentalGroups

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {S T : Scheme.{u}} [IsIntegral S] [IsIntegral T]
    (f : S ⟶ T) [IsFiniteEtale f]

local notation "a" => S.fromSpecStalk (genericPoint S)
local notation "b" => T.fromSpecStalk (genericPoint T)
local notation "K" => T.functionField
local notation "L" => S.functionField

/-- The extension of function fields lies over the given finite étale morphism. -/
theorem verticalGenericSource_comp :
    let _ : IsDominant f := ⟨f.surjective.denseRange⟩
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ b := by
  intro hd alg
  exact (Spec_functionFieldMap_fromSpecStalk f f.denseRange).symm

/-- The generic source of the cover embeds in the generic fibre. -/
theorem mono_verticalGenericSource_lift :
    let _ : IsDominant f := ⟨f.surjective.denseRange⟩
    let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
    Mono (pullback.lift a (Spec.map (CommRingCat.ofHom (algebraMap K L)))
      (verticalGenericSource_comp f)) := by
  intro hd alg
  exact mono_of_mono_fac (pullback.lift_fst _ _ _)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
