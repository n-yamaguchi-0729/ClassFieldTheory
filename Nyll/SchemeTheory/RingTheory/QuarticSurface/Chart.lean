/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Equation
public import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

/-! # A plane chart for the complement of the reduced section -/

@[expose] public section

noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace Algebra.QuarticSurface

/-- On the chart with coordinates `x/y, z/y`, the value of `y`. -/
def scale : Plane := -(X ^ 4 + ((C X) ^ 2 + 1) ^ 2)

theorem scale_ne_zero : scale ≠ 0 := by
  intro hs
  have h := congrArg (fun p : Plane => eval 0 (eval 0 p)) hs
  simp only [scale, eval_neg, eval_add, eval_pow, eval_X, eval_C, eval_one, eval_zero,
    zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0), zero_add,
    one_pow, neg_eq_zero, one_ne_zero] at h

private theorem scaled_relation {A : Type*} [CommRing A] (u v w : A) :
    (w * u) ^ 4 + (((w * v) ^ 2 + w ^ 2) ^ 2 + w ^ 5) =
      w ^ 4 * (u ^ 4 + (v ^ 2 + 1) ^ 2 + w) := by ring

/-- Polynomial parametrization before restricting to the open. -/
def parametrize : Coord →+* Plane :=
  point (C.comp C) (scale * X) scale (scale * C X) (by
    rw [scaled_relation, scale, add_neg_cancel, mul_zero])

theorem parametrize_x : parametrize x = scale * X := point_x _ _ _ _ _
theorem parametrize_y : parametrize y = scale := point_y _ _ _ _ _
theorem parametrize_z : parametrize z = scale * C X := point_z _ _ _ _ _

/-- Coordinate ring of the open `y ≠ 0`. -/
abbrev Chart := Localization.Away y

local notation "ι" => (algebraMap Coord Chart)
local notation "w" => (IsLocalization.Away.invSelf y : Chart)

/-- The two coordinate ratios are regular on the open. -/
def ratios : Plane →+* Chart :=
  eval₂RingHom
    (eval₂RingHom ((ι).comp ((AdjoinRoot.of equation).comp (C.comp C))) (ι z * w))
    (ι x * w)

theorem ratios_mul_x : ι y * ratios X = ι x := by
  rw [ratios, coe_eval₂RingHom, eval₂_X, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

theorem ratios_mul_z : ι y * ratios (C X) = ι z := by
  rw [ratios, coe_eval₂RingHom, eval₂_C, coe_eval₂RingHom, eval₂_X,
    mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one]

theorem ratios_scale : ratios scale = ι y := by
  have h := congrArg (ι) relation
  rw [map_add, map_pow, map_add, map_pow, map_add, map_pow, map_pow, map_pow,
    ← ratios_mul_x, ← ratios_mul_z, scaled_relation, map_zero] at h
  have hu := (IsLocalization.Away.algebraMap_isUnit (S := Chart) y).pow 4
  have he := hu.mul_left_cancel (h.trans (mul_zero _).symm)
  rw [scale, map_neg, map_add, map_pow, map_pow, map_add, map_pow, map_one]
  exact neg_eq_of_add_eq_zero_right he

/-- The parametrization admits a left inverse after localization. -/
theorem ratios_comp_parametrize : ratios.comp parametrize = ι := by
  apply ext
  · rw [RingHom.comp_apply, parametrize_x, map_mul, ratios_scale, ratios_mul_x]
  · rw [RingHom.comp_apply, parametrize_y, ratios_scale]
  · rw [RingHom.comp_apply, parametrize_z, map_mul, ratios_scale, ratios_mul_z]

end Algebra.QuarticSurface
