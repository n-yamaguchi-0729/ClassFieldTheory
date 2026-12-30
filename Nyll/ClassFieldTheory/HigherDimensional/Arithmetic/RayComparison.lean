/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.FiniteRay

/-! # The component group at finite level is the narrow ray class group -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open RayClass ProCGroups.Abelian

variable (m : FiniteModulus K)

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)
local notation "D" => Subgroup.connectedComponentOfOne C
local notation "N" => Modulus.narrowOfFinite m

/-- Projection to a ray group in which every real place occurs. -/
def toNarrowRay : C →ₜ* RayClassGroup N where
  toMonoidHom := QuotientGroup.mk' _
  continuous_toFun := QuotientGroup.continuous_mk

theorem toNarrowRay_ker :
    (toNarrowRay K m).toMonoidHom.ker = finiteRayUnits K m ⊔ D :=
  (QuotientGroup.ker_mk' _).trans (narrow_eq_sup_component K m)

theorem discrete_narrowRay : DiscreteTopology (RayClassGroup N) :=
  QuotientGroup.discreteTopology (isOpen_congruenceSubgroup N)

theorem finite_narrowRay : Finite (RayClassGroup N) :=
  Subgroup.finite_quotient_of_finiteIndex

variable (J : Subgroup (IdeleClassGroup K))

/-- For any presentation of the finite ray relations, removal of the
identity component imposes exactly the sign conditions at real places. -/
def finiteRayEquiv (h : finiteRayUnits K m = J) :
    ((C ⧸ J) ⧸ Subgroup.connectedComponentOfOne (C ⧸ J)) ≃ₜ* RayClassGroup N := by
  have hd := discrete_narrowRay K m
  have he : (toNarrowRay K m).toMonoidHom.ker = J ⊔ D := (toNarrowRay_ker K m).trans
    (congrArg (· ⊔ D) h)
  exact componentEquivOfLift J (toNarrowRay K m) (le_sup_left.trans he.symm.le) he
    (QuotientGroup.isQuotientMap_mk (N).congruenceSubgroup)

@[simp]
theorem finiteRayEquiv_mk (h : finiteRayUnits K m = J) (a : C) :
    finiteRayEquiv K m J h (QuotientGroup.mk (QuotientGroup.mk a)) = QuotientGroup.mk a := rfl

local notation "A" => Classes K Set.univ
local notation "D₀" => Subgroup.connectedComponentOfOne A

/-- On the spectrum of the full ring of integers all finite places
are interior. The remaining sign contribution gives the narrow group. -/
def narrowEquiv : (A ⧸ D₀) ≃* NarrowClassGroup K :=
  (finiteRayEquiv K 0 _ (finiteRayUnits_zero K)).toMulEquiv.trans
    rayClassGroupNarrowZeroEquivNarrowClassGroup

@[simp]
theorem narrowEquiv_mk (x : I) :
    narrowEquiv K (QuotientGroup.mk (fromIdele K Set.univ x)) = QuotientGroup.mk x :=
  rayClassGroupEquivIdeleQuotient_mk_mk (Modulus.narrowOfFinite 0) x

theorem narrowEquiv_symm_mk (x : I) :
    (narrowEquiv K).symm (QuotientGroup.mk x) = QuotientGroup.mk (fromIdele K Set.univ x) :=
  (narrowEquiv K).symm_apply_eq.mpr (narrowEquiv_mk K x).symm

theorem finite_component_quotient : Finite (A ⧸ D₀) := by
  have := finite_narrowRay K 0
  exact Finite.of_equiv _ ((finiteRayEquiv K 0 _ (finiteRayUnits_zero K)).symm.toEquiv)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
