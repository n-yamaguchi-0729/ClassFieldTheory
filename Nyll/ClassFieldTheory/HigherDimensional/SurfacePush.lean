/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.ProjectivePush
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.LefschetzSurface
import Nyll.SchemeTheory.Morphisms.ProjectivePullback

/-! # Realizing Chow groups of zero-cycles on smooth surface sections -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory

/-- In every dimension at least two, a single smooth projective surface
section realizes the whole Chow group and its degree-zero subgroup after
a finite extension of constants. Its degree can avoid any prescribed
finite set of primes. The surface contains the entire inverse image of
a prescribed finite set of closed points. -/
theorem exists_surface_push_bijective_coprime_through
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : 2 ≤ topologicalKrullDim X)
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (T : Scheme.{u}) (r : T ⟶ X) (t : T ⟶ Spec (.of K)) (_ : IsProper t),
        IsPullback r t p (Spec.map (CommRingCat.ofHom (algebraMap k K))) ∧
        ∃ (Y : Scheme.{u}) (j : Y ⟶ T) (_ : IsClosedImmersion j),
          Smooth (j ≫ t) ∧ GeometricallyIntegral (j ≫ t) ∧ IsProjectiveMorphism (j ≫ t) ∧
          topologicalKrullDim Y = 2 ∧ (∀ x, r x ∈ S → x ∈ Set.range j) ∧
          Function.Bijective (ChowZero.pushZero (j ≫ t) t j rfl) ∧
          Function.Bijective (ChowZero.push (j ≫ t) t j rfl) := by
  obtain ⟨K, fld, fin, alg, hK, T, r, t, ht, Y, j, hj, hs, hg, hpr, he, hr, hcov⟩ :=
    exists_smooth_lefschetz_surface_coprime_through p hp hd hS hc m hm
  have : IsProper t := MorphismProperty.of_isPullback (P := @IsProper) ht inferInstance
  have : Smooth t := MorphismProperty.of_isPullback (P := @Smooth) ht inferInstance
  have : GeometricallyIntegral t :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) ht inferInstance
  have : IsIntegral T := GeometricallyIntegral.isIntegral_of_subsingleton t
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ t)
  have ht' := hp.of_isPullback ht
  exact ⟨K, fld, fin, alg, hK, T, r, t, inferInstance, ht, Y, j, hj, hs, hg, hpr, he, hr,
    pushZero_bijective_of_pullback_isEquivalence (j ≫ t) hpr t ht' j rfl,
    push_bijective_of_pullback_isEquivalence (j ≫ t) hpr t ht' j rfl⟩

end HigherDimensionalClassFieldTheory
