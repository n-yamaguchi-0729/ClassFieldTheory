/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusIndex
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.Wiesend
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleEquivalence
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleConductors

/-! # The finiteness and comparison argument of Kerz, §10

The input at each ideal is a cycle homomorphism. Finiteness follows
from generation by cycles and the local relations. The further condition
for the limit to recover the fundamental group is characterized by
conductor bounds on abelian covers. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Mixed

variable {Y : Scheme.{u}} {U : Y.Opens} {d : ℕ}
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

open scoped HigherDimensionalClassFieldTheory.KatoSaito.ModulusIndex

variable (c : ∀ I : Modulus U, ZeroCycle U.toScheme →+ Classes I.val d)
    (ht : ∀ {I J : Modulus U} (e : I ≤ J) (a : ZeroCycle U.toScheme),
      transition (I := I.val) (J := J.val) e d (c I a) = c J a)
    (hr : ∀ I, RespectsCurveRelations p (c I))
    (hs : ∀ I, Function.Surjective (c I))

variable [IsIntegral U.toScheme] [IsDominant p] (hX : IsRegular U.toScheme)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ U.toScheme)

local notation "q" => cycleFamily p c ht hr
local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "seq" => arithmeticSequence_of_dominant p hX z

include hX hr hs in
theorem finite_of_cycleMap (I : Modulus U) : Finite (Classes I.val d) := by
  let t := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  exact (arithmeticSequence_of_dominant p hX t).finite_ofCycles (c I) (hr I) (hs I)

include hX hr hs in
theorem compact_of_cycleMaps : CompactSpace (classGroup U d) :=
  compact_classGroup U d (finite_of_cycleMap p c hr hs hX)

/-- The map in the direction from Galois theory to Nisnevich cohomology. -/
def fromGalois : B →ₜ+ classGroup U d := (q).fromGalois seq

theorem projection_fromGalois_artin (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U d I (fromGalois p c ht hr hX z (Wiesend.Mixed.artin p z a)) = c I a :=
  (q).projection_fromGalois_artin seq (OrderDual.toDual I) a

theorem fromGalois_henselianReciprocity (a : HenselianClasses p) :
    fromGalois p c ht hr hX z (henselianReciprocity p z a) = fromHenselian p c ht hr a :=
  (q).fromGalois_henselianReciprocity seq a

include hs in
theorem surjective_fromGalois : Function.Surjective (fromGalois p c ht hr hX z) :=
  (q).surjective_fromGalois seq fun i => hs (OrderDual.ofDual i)

theorem injective_iff_hasConductors :
    Function.Injective (fromGalois p c ht hr hX z) ↔ (q).HasConductors :=
  ((q).injective_iff_cofinal seq).trans ((q).cofinal_iff_hasConductors hX)

/-- Recover reciprocity from the conductor test on covers. -/
def reciprocityOfConductors
    (hc : (q).HasConductors) : classGroup U d ≃ₜ+ B :=
  (q).reciprocityEquiv seq (fun i => hs (OrderDual.ofDual i))
    (((q).cofinal_iff_hasConductors hX).mpr hc)

variable (hc : (cycleFamily p c ht hr).HasConductors)

theorem reciprocityOfConductors_symm_artin (I : Modulus U) (a : ZeroCycle U.toScheme) :
    projection U d I ((reciprocityOfConductors p c ht hr hs hX z hc).symm
      (Wiesend.Mixed.artin p z a)) = c I a :=
  projection_fromGalois_artin p c ht hr hX z I a

theorem reciprocityOfConductors_henselian (a : HenselianClasses p) :
    reciprocityOfConductors p c ht hr hs hX z hc (fromHenselian p c ht hr a) =
      henselianReciprocity p z a := by
  apply (reciprocityOfConductors p c ht hr hs hX z hc).symm.injective
  rw [ContinuousAddEquiv.symm_apply_apply]
  exact (fromGalois_henselianReciprocity p c ht hr hX z a).symm

end HigherDimensionalClassFieldTheory.KatoSaito
