/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticNormTests
public import Nyll.EtaleFundamentalGroups.Frobenius.AbelianSplitting
public import Nyll.EtaleFundamentalGroups.Frobenius.SplitClosedFibre

/-! # Complete splitting and lifting in arithmetic abelian covers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory
open scoped FintypeCatDiscrete

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X)
    (W : FiniteEtale X) [IsGalois W] [IsMulCommutative (Aut W)]

variable {E : Type u} [Field E] [Finite E]

include hX

/-- A finite-field point is a norm precisely when it lifts over its field of definition. -/
theorem fieldClass_mem_normSubgroup_iff (x : Spec (.of E) ⟶ X) :
    fieldClass p x ∈ normSubgroup p W ↔
      ∃ j : Spec (.of E) ⟶ W.left, j ≫ W.hom = x := by
  have := connectedSpace_left_of_isConnected W
  let z := X.algClosedPointHom (Classical.arbitrary X)
  let y := W.left.algClosedPointHom (Classical.arbitrary W.left)
  rw [fieldClass_mem_normSubgroup_iff_range p hX z W y]
  exact fieldPointFrobenius_mem_range_iff_lift x W z y

/-- At a closed point the lift must already exist over the residue field. -/
theorem point_mem_normSubgroup_iff (x : closedPoints X) :
    cycles p (ZeroCycle.point x) ∈ normSubgroup p W ↔
      ∃ j : Spec (X.residueField x.val) ⟶ W.left, j ≫ W.hom = X.fromSpecResidueField x.val := by
  have := p.arithmetic_finite_residueField x
  rw [← fieldClass_fromSpecResidueField p x]
  exact fieldClass_mem_normSubgroup_iff (E := X.residueField x.val) p hX W _

/-- Complete splitting in terms of the actual residue maps at all points above `x`. -/
theorem point_mem_normSubgroup_iff_split (x : closedPoints X) :
    cycles p (ZeroCycle.point x) ∈ normSubgroup p W ↔
      ∀ t : W.left, (show W.left ⟶ X from W.hom) t = x.val →
        IsIso ((show W.left ⟶ X from W.hom).residueFieldMap t) := by
  rw [point_mem_normSubgroup_iff p hX W x]
  have := p.arithmetic_jacobson
  have := p.arithmetic_finite_residueField x
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  have hfin := (f ≫ p).arithmetic_finite_residueField
  constructor
  · rintro ⟨b, hb⟩ t ht
    have htx : f t ∈ closedPoints X := ht.symm ▸ x.property
    let u : closedFibre W x :=
      ⟨⟨t, f.preimage_closedPoints_subset_closedPoints htx⟩, Subtype.ext ht⟩
    let z := X.algClosedPointHom x.val
    have : Finite (W.left.residueField t) := hfin u.val
    have hcard := (split_closedFibre W x z hfin b hb).2 u
    apply f.isIso_residue_of_card
    change f t = x.val at ht
    rw [ht]
    exact hcard.symm
  · intro hs
    have := connectedSpace_left_of_isConnected W
    have : Surjective f := IsFiniteEtale.surjective f
    obtain ⟨t, ht⟩ := f.surjective x.val
    have : IsIso (f.residueFieldMap t) := hs t ht
    rw [← ht]
    refine ⟨inv (Spec.map (f.residueFieldMap t)) ≫ W.left.fromSpecResidueField t, ?_⟩
    change (_ ≫ _) ≫ f = _
    rw [Category.assoc, ← f.SpecMap_residueFieldMap_fromSpecResidueField, IsIso.inv_hom_id_assoc]

/-- Over an extension of the finite field the lifting test becomes divisibility
by the order in the norm quotient. -/
theorem lift_iff_order_dvd (x : Spec (.of E) ⟶ X)
    (F : Type u) [Field F] [Finite F] [Algebra E F] :
    (∃ j : Spec (.of F) ⟶ W.left, j ≫ W.hom = ξ E F ≫ x) ↔
      addOrderOf (QuotientAddGroup.mk (fieldClass p x) : Classes p ⧸ normSubgroup p W) ∣
        Module.finrank E F := by
  have := connectedSpace_left_of_isConnected W
  let z := X.algClosedPointHom (Classical.arbitrary X)
  let y := W.left.algClosedPointHom (Classical.arbitrary W.left)
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  change _ ↔ Module.finrank E F • (QuotientAddGroup.mk' (normSubgroup p W)) _ = 0
  rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    mem_normSubgroup_iff p hX z W y, map_nsmul, toMul_nsmul, reciprocity_fieldClass,
    ← fieldPointFrobenius_mem_range_iff_lift _ W z y, fieldPointFrobenius_extension]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
