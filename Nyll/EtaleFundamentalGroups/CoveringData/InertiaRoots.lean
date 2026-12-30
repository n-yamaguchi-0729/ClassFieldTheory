/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaPullback
public import Nyll.EtaleFundamentalGroups.Inertia.SingleParameter
import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-! # Extending bounded covers after extracting local parameters -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale
open TopologicalSpace EtaleFundamentalGroups.Inertia

namespace SplittingRule

attribute [local instance] isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {X Y C T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral C] [IsIntegral T]
    {D : SplittingRule X} {j : X ⟶ C} [IsOpenImmersion j] {B n : ℕ}

local notation "F" => X.functionField
local notation "L" => Y.functionField
local notation "Ω" => SeparableClosure F
local notation "Λ" => SeparableClosure L
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "pY" => Y.fromSpecStalk (genericPoint Y)
local notation "ηX" => (ξ F Ω ≫ pX)
local notation "ηY" => (ξ L Λ ≫ pY)

variable (i : Y ⟶ X) [IsDominant i] (l : Y ⟶ T) [IsOpenImmersion l]
    (f : T ⟶ C) [IsProper f] (hf : l ≫ f = i ≫ j)

open NeronModelInfra

include hf in
/-- The compactified pullback has order at most the original bound once
the missing parameters admit roots of the specified invertible order. -/
theorem InertiaBound.extendsOver_of_roots [IsNormalIntegral X] [IsNormalIntegral Y]
    {k : Type u} [Field k]
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (d : T ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d]
    (h : D.InertiaBound j B n) (hn : IsUnit (n : k))
    (hr : ∀ y : closedPoints T, f y.val ∉ Set.range j → HasParameterRoot f y.val n) :
    (D.pull i).ExtendsOver l B := by
  let : Algebra F L := (functionFieldMap i).toAlgebra
  have hi : pY ≫ i = Spec.algebraMap F L ≫ pX := (functionFieldMap_fromSpecStalk i).symm
  have hs : (pY ≫ l) ≫ f = Spec.algebraMap F L ≫ pX ≫ j := by
    rw [Category.assoc, hf, ← Category.assoc pY, hi, Category.assoc]
  obtain ⟨N, hN, hB, hχ⟩ := h
  obtain ⟨e, he, M, hM, hB', ht⟩ := hN.exists_generic_pullback i
  intro E _ _ z
  refine InertiaBound.extendsOver (D := D.pull i) (j := l) ⟨M, hM, hB'.trans hB, ?_⟩ d z
  intro y σ hσ
  obtain ⟨τ, hτ, hm⟩ := ht σ
  rw [hm, pow_one]
  by_cases hy : f y.val ∈ Set.range j
  · have hu : sourceAbsoluteStalkInertiaImage (pX ≫ j) Ω (f y.val) ≤
        (fieldSourceAbsoluteGaloisHom F Ω pX).toMonoidHom.ker := by
      obtain ⟨x, hx⟩ := hy
      rw [← hx]
      exact sourceAbsoluteStalkInertiaImage_open_le_ker pX Ω j x
    have hu' : fieldSourceAbsoluteGaloisHom F Ω pX τ = 1 :=
      (sourceInertia_le_iff _ _ _).mp hu τ
        (isInertiaAt_of_square (pX ≫ j) (pY ≫ l) f hs e he y.val σ τ hτ hσ)
    rw [hu']
    exact N.one_mem
  have hcl : IsClosed ({f y.val} : Set C) := by
    simpa only [Set.image_singleton] using
      f.isClosedMap {y.val} (mem_closedPoints_iff.mp y.property)
  have := SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c _ hcl
  let : Algebra k (C.presheaf.stalk (f y.val)) := stalkAlgebra c _
  let χ := (quotientProj N).comp (fieldSourceAbsoluteGaloisHom F Ω pX)
  have hu : IsUnit (n : C.presheaf.stalk (f y.val)) := by
    simpa only [map_natCast] using hn.map (algebraMap k (C.presheaf.stalk (f y.val)))
  apply quotientProj_eq_one_iff.mp
  refine IsInertiaAt.trivial_of_parameter_root (pX ≫ j) (pY ≫ l) f hs e he y.val σ τ hτ hσ
    χ hu ?_ (hr y hy)
  intro g hg
  change quotientProj N (fieldSourceAbsoluteGaloisHom F Ω pX g) ^ n = 1
  rw [← map_pow]
  exact quotientProj_eq_one_iff.mpr (hχ ⟨f y.val, mem_closedPoints_iff.mpr hcl⟩ g hg)

end SplittingRule

end AlgebraicGeometry.FiniteEtale
