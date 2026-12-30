/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTameUnit
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorTameReduction

/-!
# Multiplication by a unit at a possibly singular point

The sign change at one step follows branch by branch from the projection
formula. Classes from the local ring have zero residue even at a singular
point.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing IsDiscreteValuationRing Stacks.Chow Stacks.Normalization

attribute [local instance] SemilocalDvrFamily.finite_index SemilocalDvrFamily.commRing
  SemilocalDvrFamily.isDomain SemilocalDvrFamily.isDiscreteValuationRing
  SemilocalDvrFamily.algebraBase SemilocalDvrFamily.isLocalHom
  SemilocalDvrFamily.algebraFractionField SemilocalDvrFamily.isScalarTower
  SemilocalDvrFamily.isFractionRing SemilocalDvrFamily.moduleFiniteResidueField

variable (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    (F : Type u) [Field F] [Algebra A F] [IsFractionRing A F]
    (hd : ringKrullDim A = 1) {n : ℕ}

local notation "N" => normalizationDvrFamily A F hd
local notation "k" => ResidueField A

open DVR

theorem oneDimResidueAt_prepend_unit (m : (N).Index) (u : Aˣ) (x : K F (n + 1)) :
    oneDimResidueAt A F hd m (n + 1) (prepend (unitInField A F u) x) =
      -prepend (Units.map (residue A).toMonoidHom u) (oneDimResidueAt A F hd m n x) := by
  let B := (N).Dvr m
  let v := Units.map (algebraMap A B).toMonoidHom u
  have hv : unitInField A F u = unitInField B F v :=
    Units.ext (IsScalarTower.algebraMap_apply A B F (u : A))
  have hr : residueUnit B v =
      Units.map (algebraMap k (ResidueField B)).toMonoidHom (Units.map (residue A).toMonoidHom u) :=
    Units.ext (ResidueField.map_residue (algebraMap A B) (u : A)).symm
  rw [oneDimResidueAt, oneDimResidueAt, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    hv, tameResidue_prepend_unit, hr, map_neg, fieldNorm_prepend]

theorem oneDimResidue_prepend_unit (u : Aˣ) (x : K F (n + 1)) :
    oneDimResidue A F hd (n + 1) (prepend (unitInField A F u) x) =
      -prepend (Units.map (residue A).toMonoidHom u) (oneDimResidue A F hd n x) := by
  rw [oneDimResidue, oneDimResidue, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
    map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m _ => oneDimResidueAt_prepend_unit A F hd m u x

theorem oneDimResidue_map (x : K A (n + 1)) :
    oneDimResidue A F hd n (map (algebraMap A F) (n + 1) x) = 0 := by
  rw [oneDimResidue_apply]
  apply Finset.sum_eq_zero
  intro m _
  rw [IsScalarTower.algebraMap_eq A ((N).Dvr m) F, map_comp, AddMonoidHom.comp_apply,
    tameResidue_map, map_zero]

end AlgebraicGeometry.RingMilnor
