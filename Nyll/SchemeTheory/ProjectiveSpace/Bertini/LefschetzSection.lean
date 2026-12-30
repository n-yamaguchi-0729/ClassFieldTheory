/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.AmpleSection
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedSection

import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-! # Lefschetz sections through prescribed closed points -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

open scoped Scheme.Modules

/-- Over a finite field, a smooth geometrically integral projective scheme
of dimension at least three admits a smooth Lefschetz section through the
entire inverse image of a prescribed finite set of closed points. The field
extension can be chosen of degree coprime to any positive integer. -/
theorem exists_smooth_lefschetz_section_coprime_through
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((d + 3 : ℕ) : WithBot ℕ∞))
    {S : Set X} (hS : S.Finite) (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (j : Y ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
        let q := j ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        IsClosedImmersion j ∧ Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim Y = ((d + 2 : ℕ) : WithBot ℕ∞) ∧
        (∀ x, pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap k K))) x ∈ S →
          x ∈ Set.range j) ∧
        (FiniteEtale.pullback j).IsEquivalence := by
  obtain ⟨K, fld, fin, alg, cop, L, inv, s, hL, _, hs, hg, hpr, he, hr, _⟩ :=
    exists_smooth_ample_section_coprime_through (d := d + 1) p hp hd hS hc m hm
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have : IsIntegral (pullback p t) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd p t)
  have hd' : (3 : WithBot ℕ∞) ≤ topologicalKrullDim ↥(pullback p t) := by
    rw [topologicalKrullDim_baseChange k K (pullback.fst p t) (pullback.snd p t) p
      (.of_hasPullback _ _), hd]
    exact_mod_cast Nat.le_add_left 3 d
  exact ⟨K, fld, fin, alg, cop, _, (zeroScheme _ L s).subschemeι, inferInstance,
    hs, hg, hpr, he, hr, FiniteEtale.isEquivalence_pullback_zeroScheme_of_smooth
      (pullback.snd p t) L hL hd' s⟩

end AlgebraicGeometry
