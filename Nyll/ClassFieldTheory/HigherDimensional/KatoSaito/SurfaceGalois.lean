/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceMaps

/-! # Quotient maps from the Galois and Wiesend groups of the open surface -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme)

local notation "e" => pointDegree q hd hU

open AlgebraicGeometry.FiniteEtale
open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

local notation "g" => interiorCycle e
local notation "ht" => transition_interiorCycle e
local notation "hr" => respectsCurveRelations_interiorCycle q p hd hU

open Topology

variable [IsIntegral U.toScheme] [IsDominant p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "seq" => arithmeticSequence_of_dominant p hU z
local notation "hs" => fun I => interiorCycle_surjective_of_isIntegral q hd hU I

/-- The continuous map out of the abelianized étale fundamental group. -/
def galois : B →ₜ+ classGroup U 2 :=
  fromGalois p g ht hr hU z

theorem galois_artin (a : ZeroCycle U.toScheme) :
    galois q p hd hU z (Wiesend.Mixed.artin p z a) = cycle q hd hU a := by
  apply classGroup_ext
  intro I
  rw [projection_cycle]
  exact projection_fromGalois_artin p g ht hr hU z I a

theorem galois_reciprocity (a : Wiesend.Mixed.Classes p) :
    galois q p hd hU z (Wiesend.Mixed.reciprocity p z a) = wiesend q p hd hU a :=
  (cycleFamily p g ht hr).fromGalois_reciprocity seq a

theorem galois_henselianReciprocity (a : HenselianClasses p) :
    galois q p hd hU z (henselianReciprocity p z a) = henselian q p hd hU a :=
  fromGalois_henselianReciprocity p g ht hr hU z a

theorem galois_quotient : IsQuotientMap (galois q p hd hU z) := by
  have h := (galois q p hd hU z).continuous
  exact h.isClosedMap.isQuotientMap h (surjective_fromGalois p g ht hr (hs) hU z)

theorem wiesend_quotient : IsQuotientMap (wiesend q p hd hU) := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  have he : ⇑(wiesend q p hd hU) = galois q p hd hU t ∘ Wiesend.Mixed.reciprocity p t :=
    funext fun a => (galois_reciprocity q p hd hU t a).symm
  rw [he]
  exact (galois_quotient q p hd hU t).comp (arithmeticSequence_of_dominant p hU t).quotient

theorem dense_henselian : DenseRange (henselian q p hd hU) :=
  (wiesend_quotient q p hd hU).surjective.denseRange.comp (dense_henselianInclusion p)
    (wiesend q p hd hU).continuous

include p in
theorem dense_cycle : DenseRange (cycle q hd hU) := by
  have he : ⇑(cycle q hd hU) = wiesend q p hd hU ∘ cycles p :=
    funext fun a => (wiesend_cycles q p hd hU a).symm
  rw [he]
  exact (wiesend_quotient q p hd hU).surjective.denseRange.comp (cycles_dense p)
    (wiesend q p hd hU).continuous

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
