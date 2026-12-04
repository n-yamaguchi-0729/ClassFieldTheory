module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteUnramifiedTower
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.NarrowRayClassModulus
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassFieldRealization
public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsBigHilbertClassField
public import Nyll.ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.BigHilbertClassFieldArtinEquiv

/-!
# The big Hilbert class field as a narrow ray class field

Its narrow-class Artin isomorphism and unramifiedness at finite primes give
a ray-class-field realization whose extension is the original field.
-/

public section

open scoped NumberField

noncomputable section

universe u

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- A big Hilbert class field realizes the narrow ray class group, with
the same extension and arithmetic Frobenius normalization. -/
theorem bigHilbertClassField_hasNarrowRayRealization
    (K : Type u) [Field K] [NumberField K]
    (E : FiniteAbelianExtension K) (hE : IsBigHilbertClassField E) :
    ∃ R : RayClassFieldRealization K (narrowRayClassModulus K),
      R.extension = E := by
  classical
  obtain ⟨artin, hartin⟩ := bigHilbertClassField_artinEquiv K E hE
  let R : RayClassFieldRealization K (narrowRayClassModulus K) := {
    extension := E
    unramifiedOutsideModulus := by
      constructor
      · intro v _
        exact IsUnramifiedAtFinitePlaces.atBasePrime hE.1 v
      · intro v hv hnot
        have hmem : (⟨v, hv⟩ : RayClass.RealPlace K) ∈
            (narrowRayClassModulus K).infinitePart :=
          Finset.mem_univ _
        exact (hnot hmem).elim
    artinEquiv := artin
    artin_frobenius := by
      intro v _ w hw
      change artin (narrowRayClassOfFinitePrime v) =
        arithmeticFrobeniusAt (K := K) w
      exact hartin v w hw }
  exact ⟨R, rfl⟩

end ClassFieldTheory
