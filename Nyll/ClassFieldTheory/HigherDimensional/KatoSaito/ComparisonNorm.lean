/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ReciprocityIntegers
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLimitNormReciprocity

/-! # The norm on degree-one Kato–Saito classes

We transport the idèle norm through the divisor presentation. At a fixed
ideal the induced map can be computed using any compatible upper ideal. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain ProCGroups.InverseSystems
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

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

local notation "A" => Scheme.Hom.opensRange j
local notation "B" => Scheme.Hom.opensRange i
local notation "E" => arithmeticLimitEquiv K A (Set.range_nonempty j)
local notation "E'" => arithmeticLimitEquiv L B (Set.range_nonempty i)

/-- The norm at two compatible ideal levels via their divisor presentations. -/
def integerNormAt (I : Ideal (𝓞 K)) (J : Ideal (𝓞 L)) (hi : I ≠ ⊥) (hj : J ≠ ⊥)
    (hc : (rayModulus L J).NormCompatible (rayModulus K I)) :
    Classes (specIdealSheafOrderIso (𝓞 L) J) 1 →+ Classes (specIdealSheafOrderIso (𝓞 K) I) 1 :=
  (arithmeticEquiv K I hi).toAddMonoidHom.comp
    ((modulusNorm K L I J hc).toMonoidHom.toAdditive.comp
      (arithmeticEquiv L J hj).symm.toAddMonoidHom)

/-- The continuous norm on the full inverse limit. -/
def integerNorm : classGroup B 1 →ₜ+ classGroup A 1 where
  toAddMonoidHom := (E).toAddEquiv.toAddMonoidHom.comp
    ((modulusLimitNorm K L U V h).toMonoidHom.toAdditive.comp
      (E').symm.toAddEquiv.toAddMonoidHom)
  continuous_toFun := (E).continuous.comp
    ((modulusLimitNorm K L U V h).continuous.comp (E').symm.continuous)

theorem integerNorm_apply (x : classGroup B 1) :
    integerNorm K L j i f hf x =
      E (Additive.ofMul (modulusLimitNorm K L U V h ((E').symm x).toMul)) := rfl

theorem integerNorm_integerClass (a : Additive (Wiesend.Arithmetic.Classes L V)) :
    integerNorm K L j i f hf (integerClass L i a) =
      integerClass K j (Additive.ofMul (classNorm K L U V h a.toMul)) := by
  rw [integerNorm_apply, integerClass_apply, ContinuousAddEquiv.symm_apply_apply]
  exact congrArg (fun b => E (Additive.ofMul b)) (modulusLimitNorm_reduction K L U V h a.toMul)

theorem projection_integerNorm (I : BoundaryIdeal K U) (J : BoundaryIdeal L V)
    (hc : (rayModulus L J.val).NormCompatible (rayModulus K I.val)) (x : classGroup B 1) :
    projection A 1 (boundaryIdealOrderIso K A (Set.range_nonempty j) I)
        (integerNorm K L j i f hf x) =
      integerNormAt K L I.val J.val I.property.1 J.property.1 hc
        (projection B 1 (boundaryIdealOrderIso L B (Set.range_nonempty i) J) x) := by
  refine (projection_arithmeticLimitEquiv K A (Set.range_nonempty j) I
    (Additive.ofMul (modulusLimitNorm K L U V h ((E').symm x).toMul))).trans ?_
  exact congrArg (fun b => arithmeticEquiv K I.val I.property.1 (Additive.ofMul b))
    ((projection_modulusLimitNorm_of_compatible K L U V h I J hc ((E').symm x).toMul).trans
      (congrArg (modulusNorm K L I.val J.val hc)
        (projection_arithmeticLimitEquiv_symm L B (Set.range_nonempty i) J x)))

theorem integerSignReciprocity_symm_norm (g : Θ ⧸ R') :
    integerNorm K L j i f hf ((integerSignReciprocity L i y).symm (Additive.ofMul g)) =
      (integerSignReciprocity K j z).symm
        (Additive.ofMul (curveSignQuotientPush K L j i f hf z y g)) := by
  change integerNorm K L j i f hf
    (E' (Additive.ofMul (modulusLimitSignQuotientEquiv L i y g))) = _
  rw [integerNorm_apply, ContinuousAddEquiv.symm_apply_apply]
  exact congrArg (fun b => E (Additive.ofMul b))
    (modulusLimitSignQuotientEquiv_norm K L j i f hf z y g)

variable [NumberField.IsTotallyComplex K]

theorem integerReciprocity_norm (a : classGroup B 1) :
    letI := NumberField.isTotallyComplex_of_algebra K L
    (integerReciprocity K j z (integerNorm K L j i f hf a)).toMul =
      F (integerReciprocity L i y a).toMul := by
  change (modulusLimitEquiv K j z).symm
    ((E).symm (integerNorm K L j i f hf a)).toMul = _
  rw [integerNorm_apply, ContinuousAddEquiv.symm_apply_apply]
  exact modulusLimitEquiv_symm_norm K L j i f hf z y ((E').symm a).toMul

end HigherDimensionalClassFieldTheory.KatoSaito
