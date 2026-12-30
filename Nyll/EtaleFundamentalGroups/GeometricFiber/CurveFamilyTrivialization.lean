/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedAbelianCover
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformAbelianTrivialization
public import Nyll.EtaleFundamentalGroups.Cohomology.CurveCharacters
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A single finite étale cover for a family of proper smooth curves

The exponent is arbitrary and the base need only be integral. Neither a
section of the family nor a finite ground field is required.
-/

public section

universe u

open CategoryTheory PreGaloisCategory TopologicalSpace
open EtaleFundamentalGroups.Cohomology
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

/-- Detect all abelian quotients annihilated by a fixed positive integer
on a proper geometric curve. An auxiliary characteristic-zero field realizes
the cyclic coefficient group even in residue characteristic dividing `n`. -/
theorem exists_cover_detectsAbelianQuotients_of_isProper_curve
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [ConnectedSpace X]
    (π : X ⟶ Spec (.of k)) [IsProper π] (hdim : topologicalKrullDim X ≤ 1)
    (x : GeometricPoint X) (n : ℕ) [NeZero n] :
    ∃ V : FiniteEtaleOver X, Nonempty (finiteEtaleFiber x V) ∧
      V.DetectsAbelianQuotients x n ∧
      Finite (ProCGroups.Abelian.abelianModPower (Aut (fiber x.hom)) n) := by
  let K := AlgebraicClosure ℚ
  let : TopologicalSpace (_root_.rootsOfUnity n K) := ⊥
  let : DiscreteTopology (_root_.rootsOfUnity n K) := ⟨rfl⟩
  have : Finite (Aut (fiber x.hom) →ₜ* _root_.rootsOfUnity n K) :=
    finite_characters_of_isProper_curve π hdim x (_root_.rootsOfUnity n K)
  exact exists_cover_detectsAbelianQuotients_of_finite_characters x n K

/-- A detecting cover on the geometric generic fibre of a proper smooth
family of geometrically connected curves. -/
theorem exists_detecting_cover_geometricGenericFibre
    {S X : Scheme.{u}} [IsIntegral S] (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (n : ℕ) [NeZero n] :
    ∃ (x : GeometricPoint (geometricGenericFibre f))
      (V : FiniteEtaleOver (geometricGenericFibre f)),
      V.DetectsAbelianQuotients x n := by
  let p := Limits.pullback.fst (S.fromSpecStalk (genericPoint S)) f
  let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
  let q : geometricGenericFibre f ⟶ Spec (.of b.residueField) := Limits.pullback.snd p b.hom
  have : SmoothOfRelativeDimension 1 q := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.snd p b.hom))
  have hd : topologicalKrullDim (geometricGenericFibre f) ≤ 1 := by
    simpa only [Nat.cast_one] using SmoothOfRelativeDimension.topologicalKrullDim_le q 1
  obtain ⟨a⟩ := (inferInstance : Nonempty (geometricGenericFibre f))
  let x := (geometricGenericFibre f).algClosedPoint a
  obtain ⟨V, _, hV, _⟩ :=
    exists_cover_detectsAbelianQuotients_of_isProper_curve q hd x n
  exact ⟨x, V, hV⟩

/-- **Simultaneous bounded-exponent trivialization for a family of curves.**
For a proper smooth family of geometrically connected curves over an
integral base, one finite étale Galois cover after shrinking the base
trivializes every finite abelian quotient killed by `n` on every geometric
fibre. Its restriction to a geometric fibre need not itself be connected. -/
theorem exists_uniform_trivializer_of_proper_smooth_curve
    {S X : Scheme.{u}} [IsIntegral S] (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (n : ℕ) [NeZero n] :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (W : FiniteEtale (Limits.pullback U.ι f)),
        IsGalois W ∧ ∀ s : GeometricPoint U.toScheme,
          TrivializesAbelianQuotients
            ((pullback (Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom)).obj W) n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨x, V, hV⟩ := exists_detecting_cover_geometricGenericFibre f n
  exact exists_uniform_trivializer_of_generic f n x V hV

end AlgebraicGeometry.FiniteEtale
