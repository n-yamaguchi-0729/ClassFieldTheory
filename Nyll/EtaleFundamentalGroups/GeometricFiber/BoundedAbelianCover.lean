/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedAbelianMonodromy
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.ProCGroups.Abelian.BoundedExponentKernel
public import Nyll.ProCGroups.Abelian.AbelianModPowerDetection

/-! # A common finite étale cover for bounded abelian quotients -/

public section

universe u w

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

/-- Finiteness of cyclic characters of order dividing `n` gives one nonempty
finite étale cover detecting every finite abelian quotient of exponent
dividing `n`. The field used to realize the cyclic target does not need to
be related to the scheme or the residue field of the base point. -/
theorem exists_cover_detectsAbelianQuotients_of_finite_characters
    {X : Scheme.{u}} [ConnectedSpace X] (x : GeometricPoint X) (n : ℕ) [NeZero n]
    (K : Type w) [Field K] [HasEnoughRootsOfUnity K n]
    [TopologicalSpace (_root_.rootsOfUnity n K)] [DiscreteTopology (_root_.rootsOfUnity n K)]
    [Finite (Aut (fiber x.hom) →ₜ* _root_.rootsOfUnity n K)] :
    ∃ V : FiniteEtaleOver X, Nonempty (finiteEtaleFiber x V) ∧
      V.DetectsAbelianQuotients x n ∧
      Finite (ProCGroups.Abelian.abelianModPower (Aut (fiber x.hom)) n) := by
  obtain ⟨U, hU⟩ :=
    ProCGroups.Abelian.exists_openNormal_le_ker_of_finite_rootsOfUnity_characters.{u + 1, u, w}
      (Aut (fiber x.hom)) n K
  obtain ⟨Y, _, y, hy⟩ := exists_galois_object_point_stabilizer_eq_any_universe
    (C := FiniteEtale X) (fiber x.hom) U
  refine ⟨(equivStacks X).functor.obj Y, ⟨(fiberStacksIso x).inv.app Y y⟩,
    (detectsAbelianQuotients_iff x _ n).mpr ?_,
    ProCGroups.Abelian.finite_abelianModPower_of_common_open_kernel n U hU⟩
  intro σ hσ A _ _ _ _ hA χ
  apply MonoidHom.mem_ker.mp
  apply hU A hA χ
  rw [← hy]
  exact hσ y

end AlgebraicGeometry.FiniteEtale
