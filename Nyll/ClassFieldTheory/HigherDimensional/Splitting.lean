/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Existence
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.FieldPoint
public import Nyll.EtaleFundamentalGroups.Frobenius.AbelianSplitting
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # Splitting of points in unramified class fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (hp : IsProjectiveMorphism p) (W : FiniteEtale X) [IsGalois W]
    [IsMulCommutative (Aut W)]

include hp

private theorem mem_normSubgroup_iff_lift (x : Spec (.of E) ⟶ X) (a : ChowZero p)
    (h : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X),
      (reciprocity p z a).toMul = fieldPointFrobenius z x) :
    a ∈ normSubgroup p W ↔ ∃ j : Spec (.of E) ⟶ W.left, j ≫ W.hom = x := by
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have := isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  have hW := isClassFieldTheory_integral (W.hom ≫ p) (hp.precomp_of_isFinite W.hom) y
  rw [normSubgroup, (isClassFieldTheory_integral p hp z).mem_norm_iff
    hW.hasReciprocityImage W.hom rfl, h z]
  exact fieldPointFrobenius_mem_range_iff_lift x W z y

/-- A closed point splits in an abelian cover precisely when its class
is a norm. The lift is defined over the residue field itself. -/
theorem point_mem_normSubgroup_iff (x : closedPoints X) :
    ChowZero.classOf p (ZeroCycle.point x) ∈ normSubgroup p W ↔
      ∃ j : Spec (X.residueField x.val) ⟶ W.left, j ≫ W.hom = X.fromSpecResidueField x.val := by
  have := p.finite_residueField_of_closed x
  apply mem_normSubgroup_iff_lift (E := X.residueField x.val) p hp W
  intro Ω _ _ z
  exact congrArg Additive.toMul (reciprocity_point p z x)

/-- The order of the point class in the norm quotient determines exactly
which finite field extensions supply a lift. This includes points presented
over non-minimal fields of definition. -/
theorem lift_iff_order_dvd (x : Spec (.of E) ⟶ X)
    (F : Type u) [Field F] [Finite F] [Algebra E F] :
    (∃ j : Spec (.of F) ⟶ W.left, j ≫ W.hom = ξ E F ≫ x) ↔
      addOrderOf (QuotientAddGroup.mk (ChowZero.fieldPoint p x) : ChowZero p ⧸ normSubgroup p W) ∣
        Module.finrank E F := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  change _ ↔ Module.finrank E F • (QuotientAddGroup.mk' (normSubgroup p W)) _ = 0
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  symm
  apply mem_normSubgroup_iff_lift p hp W
  intro Ω _ _ z
  rw [map_nsmul, toMul_nsmul, reciprocity_fieldPoint, fieldPointFrobenius_extension]
  rfl

end HigherDimensionalClassFieldTheory
