/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RayComparison
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.RayClassFieldRealization
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization

/-! # Finite level reciprocity with the actual ray class fields -/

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

open GlobalClassFieldTheory.GlobalClassFields GlobalClassFieldTheory.Reciprocity

/-- Arithmetic normalization on the actual narrow ray class field. -/
def rayArtinEquiv :
    RayClassGroup N ≃ₜ* Gal(rayClassField K (Modulus.narrowOfFinite m) / K) :=
  (commutativeGroupInversionContinuousMulEquiv (RayClassGroup N)).trans
    (rayClassFieldGaloisContinuousMulEquivRayClassGroup (K := K) N).symm

theorem rayArtinEquiv_mk (a : C) :
    rayArtinEquiv K m (QuotientGroup.mk a) =
      arithmeticGlobalNormResidueMonoidHom K (rayClassField K N) a := by
  let e := rayClassFieldGaloisContinuousMulEquivRayClassGroup (K := K) N
  change e.symm (QuotientGroup.mk' (N).congruenceSubgroup a)⁻¹ = _
  rw [ContinuousMulEquiv.symm_apply_eq, arithmeticGlobalNormResidueMonoidHom_apply, map_inv]
  exact congrArg Inv.inv
    (rayClassFieldGaloisContinuousMulEquivRayClassGroup_globalNormResidue N a).symm

variable (J : Subgroup (IdeleClassGroup K))

/-- Changing coordinates from the finite-level component group to the
Galois group of its class field preserves the Krull topology. -/
def rayFieldEquiv (h : finiteRayUnits K m = J) :
    ((C ⧸ J) ⧸ Subgroup.connectedComponentOfOne (C ⧸ J)) ≃ₜ*
      Gal(rayClassField K (Modulus.narrowOfFinite m) / K) :=
  (finiteRayEquiv K m J h).trans (rayArtinEquiv K m)

@[simp]
theorem rayFieldEquiv_mk (h : finiteRayUnits K m = J) (a : C) :
    rayFieldEquiv K m J h (QuotientGroup.mk (QuotientGroup.mk a)) =
      arithmeticGlobalNormResidueMonoidHom K (rayClassField K N) a :=
  rayArtinEquiv_mk K m a

theorem rayFieldEquiv_symm_artin (h : finiteRayUnits K m = J) (a : C) :
    (rayFieldEquiv K m J h).symm
      (arithmeticGlobalNormResidueMonoidHom K (rayClassField K N) a) =
        QuotientGroup.mk (QuotientGroup.mk a) :=
  (rayFieldEquiv K m J h).symm_apply_eq.mpr (rayFieldEquiv_mk K m J h a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
