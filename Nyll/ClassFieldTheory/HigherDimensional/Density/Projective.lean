/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Density.Descent
public import Nyll.ClassFieldTheory.HigherDimensional.Density.LowDimension
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.ProjectiveSection
public import Nyll.SchemeTheory.LocalGeometry.FiniteDimension
public import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # The image of unramified reciprocity in every dimension -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

private def ImageInDimension (d : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] {T : Scheme.{u}} [IsIntegral T]
    (t : T ⟶ Spec (.of F)) [IsProper t] [Smooth t] [GeometricallyIntegral t],
    IsProjectiveMorphism t → topologicalKrullDim T = (d : WithBot ℕ∞) →
    ∀ {A : Type u} [Field A] [IsSepClosed A] (x : Spec (.of A) ⟶ T),
      HasReciprocityImage t x

omit [IsIntegral X] in
include hp in
private theorem exists_extension_of_dimension_step {d : ℕ} (ih : ImageInDimension.{u} (d + 1))
    (hd : topologicalKrullDim X = ((d + 2 : ℕ) : WithBot ℕ∞)) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (_ : IsIntegral (Limits.pullback p (ξ k K))) (A : Type u) (_ : Field A)
        (_ : IsSepClosed A) (w : Spec (.of A) ⟶ Limits.pullback p (ξ k K)),
          HasReciprocityImage (Limits.pullback.snd p (ξ k K)) w := by
  obtain ⟨K, fld, fin, alg, hc, Y, j, hj, hs, hg, hpr, he, hconn⟩ :=
    exists_smooth_section_coprime p hp hd m hm
  let T := Limits.pullback p (ξ k K)
  let t := Limits.pullback.snd p (ξ k K)
  let q := j ≫ t
  have hT : IsIntegral T :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback p (ξ k K))
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper q := isProper_of_isProjectiveMorphism q hpr
  let w := T.genericExtensionMorphism (AlgebraicClosure T.functionField)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  have hy : HasReciprocityImage q y := ih q hpr he y
  exact ⟨K, fld, fin, alg, hc, hT, _, inferInstance, inferInstance, w,
    hy.of_connected_pullbacks j rfl hconn⟩

private theorem imageInDimension (d : ℕ) : ImageInDimension.{u} d := by
  induction d with
  | zero =>
    intro F _ _ T _ t _ _ _ _ hd A _ _ x
    rw [Nat.cast_zero] at hd
    exact (isClassFieldTheory_of_dim_zero t x hd.le).hasReciprocityImage
  | succ d ih =>
    intro F _ _ T _ t _ _ _ ht hd A _ _ x
    cases d with
    | zero =>
      rw [Nat.cast_one] at hd
      exact (isClassFieldTheory_of_dim_one t x hd).hasReciprocityImage
    | succ d =>
      obtain ⟨K, _, _, _, _, hT, B, _, _, y, hK⟩ :=
        exists_extension_of_dimension_step t ht ih hd 1 Nat.one_pos
      have : Module.Finite F K := .of_finite
      obtain ⟨M, _, _, _, hc, hT', C, _, _, w, hM⟩ :=
        exists_extension_of_dimension_step t ht ih hd (Module.finrank F K) Module.finrank_pos
      exact HasReciprocityImage.of_coprime_extensions t x K M y w hc.symm hK hM

include hp in
/-- For every smooth projective geometrically integral variety over a finite field,
Frobenius elements generate a dense subgroup of the abelianized fundamental group
and the kernel of its arithmetic projection is finite. -/
theorem hasReciprocityImage : HasReciprocityImage p z := by
  obtain ⟨d, hd⟩ := exists_nat_topologicalKrullDim p
  exact imageInDimension d p hp hd z

end HigherDimensionalClassFieldTheory
