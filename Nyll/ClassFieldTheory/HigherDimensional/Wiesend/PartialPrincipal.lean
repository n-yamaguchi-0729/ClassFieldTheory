/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrincipalPush

/-! # Naturality of a single principal-unit group on partial models -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve LocalClassFieldTheory ProCGroups.Abelian
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia FunctionField.RayClass

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


attribute [local instance] smoothOpenCurve AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {k : Type u} [Field k] [Finite k] {X Y D E : Scheme.{u}}
    [IsIntegral D] [IsIntegral E]
    (p : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 p]
    (q : E ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    (j : X ⟶ D) [IsOpenImmersion j] [IsCurve k (j ≫ p)]
    (i : Y ⟶ E) [IsOpenImmersion i] [IsCurve k (i ≫ q)]

local notation "L" => X.functionField
local notation "K" => Y.functionField
local notation "sX" => X.fromSpecStalk (genericPoint X)
local notation "sY" => Y.fromSpecStalk (genericPoint Y)

/-- Only a square on the partial models and a compatible pair of closed
points is required. No étaleness is needed on either curve. -/
theorem localPrincipal_le_comap_curvePush
    (f : X ⟶ Y) [IsDominant f] [LocallyOfFiniteType f] (hf : f ≫ i ≫ q = j ≫ p)
    (l : D ⟶ E) (hl : j ≫ l = f ≫ i)
    (x : closedPoints D) (y : closedPoints E) (hy : l x.val = y.val) :
    localPrincipal p j x ≤ (localPrincipal q i y).comap (curvePush (j ≫ p) (i ≫ q) f hf) := by
  let _ : Algebra k L := (baseToFunctionField (j ≫ p)).toAlgebra
  let _ : Algebra k K := (baseToFunctionField (i ≫ q)).toAlgebra
  let _ := curveFunctionField (j ≫ p)
  let _ := curveFunctionField (i ≫ q)
  let _ : Algebra K L := (f.denseFieldMap f.denseRange).toAlgebra
  have := curveFieldTower _ _ f hf
  have := finite_curveField _ _ f hf
  have hs : (sX ≫ j) ≫ l = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ sY ≫ i := by
    rw [Category.assoc, hl, ← Category.assoc _ sY]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ i) (Spec_functionFieldMap_fromSpecStalk f f.denseRange).symm)
  have hx := (Category.assoc sX j p).trans (fromSpecStalk_genericPoint_comp_base (j ≫ p))
  have hi := (Category.assoc sY i q).trans (fromSpecStalk_genericPoint_comp_base (i ≫ q))
  have he := closedPointSourcePlace_restrict q p _ hi _ hx l hs x y hy
  have h := curvePush_principalImage (j ≫ p) (i ≫ q) f hf
    (closedPointSourcePlace p (sX ≫ j) hx x)
  rw [he] at h
  exact h

end HigherDimensionalClassFieldTheory.Wiesend
