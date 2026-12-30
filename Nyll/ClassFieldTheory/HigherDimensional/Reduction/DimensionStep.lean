/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Degree
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.KernelLifting
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Torsion
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.LefschetzSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBijective

/-! # Reduction of kernel classes using Lefschetz sections -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p) (z : Spec (.of Ω) ⟶ X)

include hp in
/-- A single kernel class in dimension at least three is the pushforward
of one kernel class on a smooth projective variety one dimension lower.
The extension of constants can avoid any prescribed finite set of primes. -/
theorem exists_kernel_push_of_dimension_succ {d : ℕ}
    (hd : topologicalKrullDim X = ((d + 3 : ℕ) : WithBot ℕ∞))
    (a : ChowZero p) (ha : reciprocity p z a = 0) (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of K)) (_ : IsProper q)
        (_ : Smooth q) (_ : GeometricallyIntegral q) (i : Y ⟶ X) (_ : IsFinite i),
        i ≫ p = q ≫ ξ k K ∧ IsProjectiveMorphism q ∧
        topologicalKrullDim Y = ((d + 2 : ℕ) : WithBot ℕ∞) ∧
        ∃ (A : Type u) (_ : Field A) (_ : IsSepClosed A) (y : Spec (.of A) ⟶ Y)
          (b : ChowZero q), reciprocity q y b = 0 ∧ ChowZero.intrinsicPush q p i b = a := by
  have ht := ChowZero.isAddTorsion_degree_ker p
  have h0 := reciprocity_ker_le_degree_ker p z (show a ∈ (reciprocity p z).ker from ha)
  have hn : 0 < addOrderOf a := by
    let u : (ChowZero.degree p).ker := ⟨a, h0⟩
    exact (AddSubgroup.addOrderOf_coe u).symm ▸ addOrderOf_pos_iff.mpr (ht u)
  obtain ⟨a, rfl⟩ := ChowZero.classOf_surjective p a
  let S : Set X := Subtype.val '' (a.support : Set (closedPoints X))
  have hs : S.Finite := (Finset.finite_toSet _).image _
  have hc : ∀ x ∈ S, IsClosed ({x} : Set X) := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  obtain ⟨K, fld, fin, alg, hc', Y, j, hj, hq, hg, hpr, he, hr, hj'⟩ :=
    exists_smooth_lefschetz_section_coprime_through p hp hd hs hc _ (Nat.mul_pos hm hn)
  obtain ⟨hcm, hcn⟩ := Nat.coprime_mul_iff_right.mp hc'
  have := ZeroCycle.finite_specMap (k := k) K
  let T := Limits.pullback p (ξ k K)
  let f := Limits.pullback.fst p (ξ k K)
  let t := Limits.pullback.snd p (ξ k K)
  let q := j ≫ t
  have : IsIntegral T := GeometricallyIntegral.isIntegral_of_subsingleton t
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper q := isProper_of_isProjectiveMorphism q hpr
  let w := T.genericExtensionMorphism (AlgebraicClosure T.functionField)
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  have hπ := (abelianFundamentalGroupHom_bijective_of_bijective y j w
    (fundamentalGroupHom_bijective_of_pullback_isEquivalence j y)).injective
  have hsupport : ∀ u ∈ a.support, f ⁻¹' {u.val} ⊆ Set.range j := by
    intro u hu x hx
    exact hr x ⟨u, hu, hx.symm⟩
  rw [reciprocity_classOf] at ha
  obtain ⟨b, hb, hb'⟩ := exists_kernel_push_of_section p z K w j q y hπ a hsupport ha hcn
  refine ⟨K, fld, fin, alg, hcm, Y, inferInstance, q, inferInstance, hq, hg, j ≫ f,
    inferInstance, ?_, hpr, he, _, inferInstance, inferInstance, y, ChowZero.classOf q b,
    (reciprocity_classOf q y b).trans hb, hb'⟩
  rw [Category.assoc, show f ≫ p = t ≫ ξ k K from Limits.pullback.condition]
  exact (Category.assoc _ _ _).symm

end HigherDimensionalClassFieldTheory
