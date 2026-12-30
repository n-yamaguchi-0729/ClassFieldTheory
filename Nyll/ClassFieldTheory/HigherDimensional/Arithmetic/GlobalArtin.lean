/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.MathlibTopologicalGlobalReciprocity
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.ArithmeticNormalization

/-! # Global reciprocity on the separable closure, in arithmetic normalization -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open GlobalClassFieldTheory.Reciprocity

local notation "G" => TopologicalAbelianization Gal(SeparableClosure K / K)

/-- The geometric Artin equivalence is inverted to match the arithmetic
Frobenius used for closed points on schemes. -/
def artinEquiv : ideleClassComponentQuotient K ≃ₜ* G :=
  ((ideleClassComponentQuotientEquivMaximalAbelianGalois K).trans
    (absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K).symm).trans
    (commutativeGroupInversionContinuousMulEquiv G)

/-- Global arithmetic Artin map in the generic-field coordinates of étale π₁. -/
def absoluteArtin : IdeleClassGroup K →ₜ* G where
  toMonoidHom := (artinEquiv K).toMulEquiv.toMonoidHom.comp
    (QuotientGroup.mk' (ideleClassIdentityComponent K))
  continuous_toFun := (artinEquiv K).continuous.comp QuotientGroup.continuous_mk

theorem absoluteArtin_maximal (a : IdeleClassGroup K) :
    absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K (absoluteArtin K a) =
      (maximalAbelianGlobalArtin K a)⁻¹ := by
  let e := absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K
  change e (e.symm (ideleClassComponentQuotientEquivMaximalAbelianGalois K
    (QuotientGroup.mk' (ideleClassIdentityComponent K) a)))⁻¹ = _
  rw [map_inv, e.apply_symm_apply, ideleClassComponentQuotientEquivMaximalAbelianGalois_mk]

/-- Agreement with the existing Artin map in Mathlib's absolute Galois group,
including the change of normalization. -/
theorem absoluteArtin_mathlib (a : IdeleClassGroup K) :
    absoluteArtin K a =
      (absoluteGaloisGroupAbelianizationEquivSeparable K (mathlibGlobalArtin K a))⁻¹ := by
  let e := absoluteGaloisGroupAbelianizationEquivSeparable K
  let t := (ideleClassComponentQuotientEquivMaximalAbelianGalois K).trans
    (absoluteTopologicalAbelianizationEquivMaximalAbelianGalois K).symm
  let b := QuotientGroup.mk' (ideleClassIdentityComponent K) a
  change (t b)⁻¹ = (e (e.symm (t b)))⁻¹
  rw [e.apply_symm_apply]

theorem isQuotientMap_absoluteArtin : IsQuotientMap (absoluteArtin K) :=
  (artinEquiv K).toHomeomorph.isQuotientMap.comp
    (QuotientGroup.isQuotientMap_mk (ideleClassIdentityComponent K))

theorem surjective_absoluteArtin : Function.Surjective (absoluteArtin K) :=
  (isQuotientMap_absoluteArtin K).surjective

theorem isOpenMap_absoluteArtin : IsOpenMap (absoluteArtin K) :=
  (artinEquiv K).toHomeomorph.isOpenMap.comp QuotientGroup.isOpenMap_coe

theorem absoluteArtin_ker :
    (absoluteArtin K).toMonoidHom.ker = Subgroup.connectedComponentOfOne (IdeleClassGroup K) := by
  ext a
  change artinEquiv K (QuotientGroup.mk a) = 1 ↔ a ∈ ideleClassIdentityComponent K
  rw [map_eq_one_iff _ (artinEquiv K).injective]
  exact QuotientGroup.eq_one_iff a

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
