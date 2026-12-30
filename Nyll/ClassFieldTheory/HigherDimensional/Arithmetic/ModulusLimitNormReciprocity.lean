/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitReal
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitRayNorm

/-! # Norm functoriality of arithmetic reciprocity in the ray limits

The pushforward of fundamental groups commutes with norms at all
compatible finite levels and on the projective limits. Both the full
comparison for totally complex fields and the real sign correction are
functorial.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Y ⟶ X)
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)

local notation "U" => places K (Set.range j)
local notation "V" => places L (Set.range i)
local notation "h" => maps_places K L j i f hf
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Θ" => TopologicalAbelianization π₁ᵉᵗ(y)
local notation "F" => abelianFundamentalGroupHom (X := Y) (Y := X) y f z
local notation "R" => MonoidHom.range (curveSign K j z)
local notation "R'" => MonoidHom.range (curveSign L i y)

theorem fundamentalModulusLimit_norm (g : Θ) :
    modulusLimitNorm K L U V h (fundamentalModulusLimit L i y g) =
      fundamentalModulusLimit K j z (F g) := by
  obtain ⟨a, rfl⟩ := curveReciprocity_surjective L i y g
  rw [curveReciprocity_push K L j i f hf z y,
    fundamentalModulusLimit_curveReciprocity, fundamentalModulusLimit_curveReciprocity]
  exact modulusLimitNorm_reduction K L U V h a

include hf in
theorem fundamentalModulusReduction_norm (I : BoundaryIdeal K U) (J : BoundaryIdeal L V)
    (hc : (rayModulus L J.val).NormCompatible (rayModulus K I.val)) (g : Θ) :
    modulusNorm K L I.val J.val hc (fundamentalModulusReduction L i y J g) =
      fundamentalModulusReduction K j z I (F g) :=
  (projection_modulusLimitNorm_of_compatible K L U V h I J hc
    (fundamentalModulusLimit L i y g)).symm.trans
      (congrArg ((modulusSystem K U).projection (OrderDual.toDual I))
        (fundamentalModulusLimit_norm K L j i f hf z y g))

include hf in
theorem curveSign_range_le_comap : R' ≤ (R).comap (F).toMonoidHom := by
  rw [← fundamentalModulusLimit_ker, ← fundamentalModulusLimit_ker]
  intro g hg
  change fundamentalModulusLimit K j z (F g) = 1
  change fundamentalModulusLimit L i y g = 1 at hg
  rw [← fundamentalModulusLimit_norm K L j i f hf z y, hg, map_one]

/-- Pushforward on abelian fundamental groups modulo the action of the real signs. -/
def curveSignQuotientPush : (Θ ⧸ R') →ₜ* (Π ⧸ R) where
  toMonoidHom := QuotientGroup.map _ _ (F).toMonoidHom
    (curveSign_range_le_comap K L j i f hf z y)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk R').continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp (F).continuous)

@[simp]
theorem curveSignQuotientPush_mk (g : Θ) :
    curveSignQuotientPush K L j i f hf z y (QuotientGroup.mk g) = QuotientGroup.mk (F g) := rfl

theorem modulusLimitSignQuotientEquiv_norm (a : Θ ⧸ R') :
    modulusLimitNorm K L U V h (modulusLimitSignQuotientEquiv L i y a) =
      modulusLimitSignQuotientEquiv K j z (curveSignQuotientPush K L j i f hf z y a) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
  rw [curveSignQuotientPush_mk, modulusLimitSignQuotientEquiv_mk,
    modulusLimitSignQuotientEquiv_mk, fundamentalModulusLimit_norm K L j i f hf z y]

theorem rayLimitSignQuotientEquiv_norm (a : Θ ⧸ R') :
    rayLimitNorm K L U V h (rayLimitSignQuotientEquiv L i y a) =
      rayLimitSignQuotientEquiv K j z (curveSignQuotientPush K L j i f hf z y a) := by
  change rayLimitNorm K L U V h
      (modulusRayLimitEquiv L V (modulusLimitSignQuotientEquiv L i y a)) =
    modulusRayLimitEquiv K U (modulusLimitSignQuotientEquiv K j z
      (curveSignQuotientPush K L j i f hf z y a))
  rw [rayLimitNorm_modulusRayLimitEquiv, modulusLimitSignQuotientEquiv_norm K L j i f hf z y]

variable [NumberField.IsTotallyComplex K]

theorem modulusLimitEquiv_norm (g : Θ) :
    letI := NumberField.isTotallyComplex_of_algebra K L
    modulusLimitNorm K L U V h (modulusLimitEquiv L i y g) = modulusLimitEquiv K j z (F g) :=
  fundamentalModulusLimit_norm K L j i f hf z y g

theorem modulusLimitEquiv_symm_norm (a : (modulusSystem L V).inverseLimit) :
    letI := NumberField.isTotallyComplex_of_algebra K L
    (modulusLimitEquiv K j z).symm (modulusLimitNorm K L U V h a) =
      F ((modulusLimitEquiv L i y).symm a) := by
  let := NumberField.isTotallyComplex_of_algebra K L
  apply (modulusLimitEquiv K j z).symm_apply_eq.mpr
  rw [← modulusLimitEquiv_norm K L j i f hf z y, ContinuousMulEquiv.apply_symm_apply]

theorem rayLimitEquiv_norm (g : Θ) :
    letI := NumberField.isTotallyComplex_of_algebra K L
    rayLimitNorm K L U V h (rayLimitEquiv L i y g) = rayLimitEquiv K j z (F g) := by
  let := NumberField.isTotallyComplex_of_algebra K L
  change rayLimitNorm K L U V h (modulusRayLimitEquiv L V (modulusLimitEquiv L i y g)) =
    modulusRayLimitEquiv K U (modulusLimitEquiv K j z (F g))
  rw [rayLimitNorm_modulusRayLimitEquiv, modulusLimitEquiv_norm K L j i f hf z y]

theorem rayLimitEquiv_symm_norm (a : (raySystem L V).inverseLimit) :
    letI := NumberField.isTotallyComplex_of_algebra K L
    (rayLimitEquiv K j z).symm (rayLimitNorm K L U V h a) = F ((rayLimitEquiv L i y).symm a) := by
  let := NumberField.isTotallyComplex_of_algebra K L
  apply (rayLimitEquiv K j z).symm_apply_eq.mpr
  rw [← rayLimitEquiv_norm K L j i f hf z y, ContinuousMulEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
