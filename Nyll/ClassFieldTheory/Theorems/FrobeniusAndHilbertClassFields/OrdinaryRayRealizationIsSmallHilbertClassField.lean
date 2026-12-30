module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.FiniteUnramifiedTower
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.OrdinaryRayClassModulus
public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.RayClassFieldRealization
public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.IsSmallHilbertClassField
public import Nyll.ClassFieldTheory.Theorems.ConductorsAndRayClassFields.ExistsRayArtinModulusProjection
public import Nyll.ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldExists
public import Nyll.ClassFieldTheory.Theorems.FrobeniusAndHilbertClassFields.SmallHilbertClassFieldOrdinaryRayRealization

/-!
# An ordinary ray realization is a small Hilbert class field

The Frobenius-normalized realization of the ordinary ray class group is
maximal among finite abelian extensions unramified at all places.
-/

public section

open scoped NumberField

noncomputable section

universe u

namespace ClassFieldTheory

open NumberField IsDedekindDomain

/-- Every realization of the ordinary ray class group is a small Hilbert
class field, including its maximality property. -/
theorem ordinaryRayRealization_isSmallHilbertClassField
    (K : Type u) [Field K] [NumberField K]
    (R : RayClassFieldRealization K (ordinaryRayClassModulus K)) :
    IsSmallHilbertClassField R.extension := by
  obtain ⟨E, hE⟩ := exists_smallHilbertClassField K
  obtain ⟨S, hS⟩ := smallHilbertClassField_hasOrdinaryRayRealization K E hE
  subst E
  obtain ⟨f, _⟩ :=
    exists_rayArtin_modulusProjection
      (le_refl (ordinaryRayClassModulus K)) S R
  constructor
  · constructor
    · apply (IsUnramifiedAtFinitePlaces.iff_forall_below K R.extension).mpr
      intro v
      exact R.unramifiedOutsideModulus.1 v (by
        change v ∉ (0 : RayClass.FiniteModulus K).support
        rw [Finsupp.support_zero]
        exact Finset.notMem_empty _)
    · refine ⟨fun w => ?_⟩
      by_contra hw
      have hvreal : (w.comap (algebraMap K R.extension)).IsReal :=
        (InfinitePlace.not_isUnramified_iff.mp hw).2
      have hbase := R.unramifiedOutsideModulus.2
        (w.comap (algebraMap K R.extension)) hvreal
        (by simp only [ordinaryRayClassModulus, Finset.notMem_empty, not_false_eq_true])
      exact hw (hbase w rfl)
  · intro F hF
    obtain ⟨g⟩ := hE.2 F hF
    exact ⟨f.comp g⟩

end ClassFieldTheory
