/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.AmpleMember
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.FiniteFields
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmoothIrreducibleMember

/-! # Smooth projective sections over coprime extensions -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Bertini Stacks.Bertini.ProjectiveSubscheme

namespace AlgebraicGeometry

open scoped Scheme.Modules

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} {d : ℕ}

/-- In dimension at least two a smooth, geometrically integral projective
variety over a finite field admits a smooth projective section one dimension
lower after a finite extension of degree prime to any given positive integer.
Every connected finite étale cover of the extended variety stays connected
on this section. -/
theorem exists_smooth_section_coprime (p : X ⟶ Spec (.of k)) [sm : Smooth p] [pr : IsProper p]
    [gi : GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((d + 2 : ℕ) : WithBot ℕ∞)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (j : Y ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
        let q := j ≫ pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        IsClosedImmersion j ∧ Smooth q ∧ GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim Y = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
        ∀ {V : Scheme.{u}} (g : V ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap k K))))
          [IsFinite g] [Etale g] [ConnectedSpace V], ConnectedSpace ↑(pullback j g) := by
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨n, i, hi, rfl⟩ := hp
  let D := family i
  have : IsProper D.toBase := pr
  have : Smooth D.toBase := sm
  have : GeometricallyIntegral D.toBase := gi
  have : Nonempty D.X := inferInstanceAs (Nonempty X)
  have hgen := family_generates i
  have himm := family_isImmersive i
  have hL := D.isAmple_of_isImmersive hgen (Pi.basisFun k (Fin (n + 1)))
    (himm n (Pi.basisFun k (Fin (n + 1))))
  obtain ⟨K, fld, fin, alg, hc, a, hn, hs⟩ := D.exists_smooth_nonzero_coprime hgen himm m hm
  obtain ⟨hg, he, hconn⟩ := specializedDivisor_of_smooth_of_ne_zero D K hL hd a hn hs
  let j := (D.specializedDivisor K a).subschemeι
  have hp : IsProjectiveMorphism D.toBase := ⟨n, i, hi, rfl⟩
  have hp' : IsProjectiveMorphism (D.baseChangeToSpec K) :=
    hp.baseChange (Spec.map (CommRingCat.ofHom (algebraMap D.k K)))
  obtain ⟨r, b, hb, heq⟩ := hp'
  have hj : IsClosedImmersion j := inferInstance
  have hpr : IsProjectiveMorphism (j ≫ D.baseChangeToSpec K) :=
    ⟨r, j ≫ b, inferInstance, by rw [Category.assoc, heq]⟩
  exact ⟨K, fld, fin, alg, hc, _, j, hj, hs, hg, hpr, he, hconn⟩

end AlgebraicGeometry
