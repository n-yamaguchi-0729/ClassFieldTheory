/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnitInertia
public import Nyll.EtaleFundamentalGroups.Inertia.StalkRadical
import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly

/-! # Removing ramification of bounded curve characters -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian EtaleFundamentalGroups.Inertia

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {X Y C D : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : C ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d] [IsProper d]
    (j : X ⟶ C) [IsOpenImmersion j] (hj : j ≫ d = c)
    (r : Y ⟶ Spec (.of k)) [IsCurve k r] [SmoothOfRelativeDimension 1 r]
    (q : D ⟶ Spec (.of k)) [IsIntegral D] [SmoothOfRelativeDimension 1 q]
    (l : Y ⟶ D) [IsOpenImmersion l] (i : X ⟶ Y) [Etale i] (hi : i ≫ r = c)
    (f : C ⟶ D) [IsProper f] (hf : j ≫ f = i ≫ l)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]

local notation "F" => Y.functionField
local notation "L" => X.functionField
local notation "Ω" => SeparableClosure L
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "pY" => Y.fromSpecStalk (genericPoint Y)
local notation "η" => (ξ L Ω ≫ pX)

include hj q hf in
/-- Suppose a finite exponent is invertible and each point lying over
the omitted set admits an actual root of a parameter. The restricted
character vanishes on ordinary boundary units, even at any additional
punctures in the source. -/
theorem curveUnits_le_ker_of_parameter_roots (ht : IsAddTorsion T)
    (φ : CurveClasses r →+ T) (hc : Continuous φ) {n : ℕ} (hn : IsUnit (n : k))
    (hφ : ∀ a, n • φ a = 0)
    (hr : ∀ x : closedPoints C, f x.val ∉ Set.range l → HasParameterRoot f x.val n) :
    curveUnits c ≤ (φ.comp (curvePush c r i hi)).ker := by
  have : IsIntegral X := inferInstance
  have : IsIntegral Y := inferInstance
  have : ConnectedSpace Y := inferInstance
  have : Smooth i := inferInstance
  have : UniversallyOpen i := inferInstance
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have := Smooth.isNormalIntegral_of_isIntegral r
  have : IsDominant i := ⟨i.isOpenMap.isOpen_range.dense (Set.range_nonempty i)⟩
  let : Algebra F L := (functionFieldMap i).toAlgebra
  have : Algebra.IsSeparable F L := (isSeparable_functionField_iff_residueField i).mpr inferInstance
  let : Algebra F Ω := ((algebraMap L Ω).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosure F Ω := ⟨inferInstance, Algebra.IsSeparable.trans F L Ω⟩
  have hp : pX ≫ i = Spec.algebraMap F L ≫ pY := (functionFieldMap_fromSpecStalk i).symm
  have he : η ≫ i = ξ F Ω ≫ pY := by
    rw [Category.assoc, hp, ← Category.assoc, affineFieldSource_comp]
  have hs : (pX ≫ j) ≫ f = Spec.algebraMap F L ≫ pY ≫ l := by
    rw [Category.assoc, hf, ← Category.assoc pX, hp, Category.assoc]
  let y := ξ F Ω ≫ pY
  obtain ⟨χ, hχ, hval⟩ := exists_bounded_curve_character r y ht φ hc hφ
  let u := fieldSourceAbsoluteGaloisHom F Ω pY
  let ψ := χ.comp ((TopologicalAbelianization.mkₜ _).comp u)
  have hu : u.toMonoidHom.ker ≤ ψ.toMonoidHom.ker := by
    intro g hg
    change χ (TopologicalAbelianization.mk _ (u g)) = 1
    rw [show u g = 1 from hg, map_one, map_one]
  have hk := unramified_of_parameter_roots (pX ≫ j) Ω f ψ (fun g => hχ _) l pY q d hs hu hn hr
  intro a ha
  obtain ⟨σ, hσ, h⟩ := curveUnit_lift c d j hj ha
  have h₁ : ψ (σ.restrictScalars F) = 1 := hk hσ
  have h₂ : (curveArtin r y (curvePush c r i hi a)).toMul =
      TopologicalAbelianization.mk _ (u (σ.restrictScalars F)) := by
    rw [← curveArtin_push c η r i hi y, h, abelianFundamentalGroupHom_mk _ _ _
      (eqToIso (congrArg fiber he))]
    exact congrArg (TopologicalAbelianization.mk _)
      (fieldSourceAbsoluteGaloisHom_naturality F L Ω i pX pY he σ)
  change φ (curvePush c r i hi a) = 0
  rw [← hval, h₂]
  exact congrArg Multiplicative.toAdd h₁

end HigherDimensionalClassFieldTheory.Wiesend
