/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNorm
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Norms in a tower on symbols lifted from the base

The transfer of a single unit with an arbitrary tail from the base is
controlled by transitivity of the field norm. Prepending further entries
from the base preserves the tower identity.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor

open Module

variable (F E L : Type u) [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L]
    [Algebra F L] [IsScalarTower F E L] [FiniteDimensional F E] [FiniteDimensional E L]
    [FiniteDimensional F L] {n : ℕ}

local notation "ι" => algebraMap F L
local notation "N" => fieldNorm F L
local notation "N₁" => fieldNorm F E
local notation "N₂" => fieldNorm E L

theorem fieldNorm_trans_zero (x : K L 0) :
    (N₁) 0 ((N₂) 0 x) = (N) 0 x := by
  apply (intEquiv F).injective
  rw [intEquiv_fieldNorm, intEquiv_fieldNorm, intEquiv_fieldNorm,
    ← mul_assoc, ← Nat.cast_mul, finrank_mul_finrank]

theorem fieldNorm_trans_one (x : K L 1) :
    (N₁) 1 ((N₂) 1 x) = (N) 1 x := by
  apply (unitsEquiv F).injective
  apply Additive.toMul.injective
  change (toUnits _).toMul = (toUnits _).toMul
  rw [toUnits_fieldNorm, toUnits_fieldNorm, toUnits_fieldNorm]
  exact Units.ext (Algebra.norm_norm (R := F) (S := E))

theorem fieldNorm_trans_prepend_map (a : Lˣ) (x : K F n) :
    (N₁) (n + 1) ((N₂) (n + 1) (prepend a (map (ι) n x))) =
      (N) (n + 1) (prepend a (map (ι) n x)) := by
  rw [fieldNorm_prepend_map F L, IsScalarTower.algebraMap_eq F E L, map_comp,
    AddMonoidHom.comp_apply, fieldNorm_prepend_map, fieldNorm_prepend_map]
  exact congrArg (fun u => prepend u x) (Units.ext (Algebra.norm_norm (R := F) (S := E)))

theorem fieldNorm_trans_prepend (a : Fˣ) (x : K L n)
    (h : (N₁) n ((N₂) n x) = (N) n x) :
    (N₁) (n + 1) ((N₂) (n + 1) (prepend (Units.map (ι).toMonoidHom a) x)) =
      (N) (n + 1) (prepend (Units.map (ι).toMonoidHom a) x) := by
  have hu : Units.map (ι).toMonoidHom a =
      Units.map (algebraMap E L).toMonoidHom (Units.map (algebraMap F E).toMonoidHom a) :=
    Units.ext (IsScalarTower.algebraMap_apply F E L (a : F))
  rw [fieldNorm_prepend F L, hu, fieldNorm_prepend, fieldNorm_prepend, h]

end AlgebraicGeometry.RingMilnor
