/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.AlgebraicGeometry.CurveLocalRing.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.FibreRegularity

/-! # Smooth points of normal covers over divisorial points -/

public section

universe u

open CategoryTheory Order

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [LocallyQuasiFinite f]

/-- A quasi-finite morphism preserves strict specialization. -/
theorem coheight_le_of_locallyQuasiFinite (y : Y) : coheight y ≤ coheight (f y) := by
  apply coheight_le_coheight_apply_of_strictMono
  intro a b hab
  have h : b ⤳ a := hab.le
  refine ⟨h.map f.continuous, ?_⟩
  intro he
  exact hab.ne ((f.isDiscrete_preimage_singleton (f a)).eq_of_specializes h
    ((h.map f.continuous).antisymm he).eq rfl).symm

/-- Normality gives regularity over a divisorial point of the target.
This also works for horizontal divisors and vertical fibres over the integers. -/
theorem regular_stalk_of_dim_one [IsNormal Y] [IsLocallyNoetherian Y]
    (y : Y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 1) :
    IsRegularLocalRing (Y.presheaf.stalk y) := by
  have h : coheight y ≤ 1 := by
    apply (coheight_le_of_locallyQuasiFinite f y).trans
    rw [ringKrullDim_stalk_eq_coheight] at hd
    exact le_of_eq (WithBot.coe_eq_coe.mp (hd.trans WithBot.coe_one.symm))
  have := IsNormal.stalk_isDomain y
  have := IsNormal.stalk_normal y
  rcases eq_or_lt_of_le h with h' | h'
  · have he : ringKrullDim (Y.presheaf.stalk y) = 1 := by
      rw [ringKrullDim_stalk_eq_coheight, h', WithBot.coe_one]
    exact ((isDiscreteValuationRing_tfae_of_ringKrullDim_eq_one _ he).out 2 1).mp
      (IsNormalRing.of_isIntegrallyClosed _)
  · have : Ring.KrullDimLE 0 (Y.presheaf.stalk y) :=
      ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr (by
        rw [ringKrullDim_stalk_eq_coheight, Order.lt_one_iff.mp h', WithBot.coe_zero])
    let := (Ring.KrullDimLE.isField_of_isDomain (R := Y.presheaf.stalk y)).toField
    infer_instance

/-- A normal variety over a perfect field is smooth at every point
above a point of codimension one under a quasi-finite map. -/
theorem exists_smooth_open_of_dim_one [IsNormal Y]
    {k : Type u} [Field k] [PerfectField k] (q : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType q] (y : Y) (hd : ringKrullDim (X.presheaf.stalk (f y)) = 1) :
    ∃ U : Y.Opens, y ∈ U ∧ Smooth (U.ι ≫ q) := by
  have := LocallyOfFiniteType.isLocallyNoetherian q
  have hr := regular_stalk_of_dim_one f y hd
  obtain ⟨U, hy, hU⟩ := (smoothAt_iff_isRegularLocalRing_stalk q y (by infer_instance)).mpr hr
  refine ⟨U, hy, ?_⟩
  rw [← q.resLE_comp_ι (U := ⊤) le_top]
  infer_instance

end AlgebraicGeometry
