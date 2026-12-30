/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Density.IntegralDegree
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Transfer
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.CoprimeExtensions
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmeticKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedPullbacks

/-! # Descent of the reciprocity image and the geometric kernel -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.HasReciprocityImage

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [IsProper p] {z : Spec (.of Ω) ⟶ X}
    {q : Y ⟶ Spec (.of k)} [IsProper q] {y : Spec (.of L) ⟶ Y}

/-- A morphism preserving connectedness of finite étale covers carries both
image assertions from its source to its target. -/
theorem of_connected_pullbacks (f : Y ⟶ X) [IsProper f] (he : f ≫ p = q)
    (hs : ∀ {V : Scheme.{u}} (g : V ⟶ X) [IsFinite g] [Etale g] [ConnectedSpace V],
      ConnectedSpace ↑(Limits.pullback f g)) (hq : HasReciprocityImage q y) :
    HasReciprocityImage p z := by
  have hi := abelianFundamentalGroupHom_surjective_of_connected_pullbacks f hs y z
  refine ⟨denseRange_of_surjective_fundamentalGroup f he hi hq.dense, ?_⟩
  have hh : f ≫ p = q ≫ ξ k k := by
    rw [he]
    have he' : ξ k k = 𝟙 _ := by
      change Spec.map (𝟙 _) = _
      rw [Spec.map_id]
    rw [he', Category.comp_id]
  apply finite_abelianArithmetic_ker_of_finiteIndex p z q y f hh _ hq.finite
  rw [MonoidHom.range_eq_top_of_surjective _ hi]
  infer_instance

/-- Density descends by coprimality, while a single connected cover
suffices for the finiteness assertion. -/
theorem of_coprime_extensions (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X) (K M : Type u) [Field K] [Field M] [Finite K] [Finite M]
    [Algebra k K] [Algebra k M]
    [IsIntegral (Limits.pullback p (ξ k K))] [IsIntegral (Limits.pullback p (ξ k M))]
    {A B : Type u} [Field A] [Field B] [IsSepClosed A] [IsSepClosed B]
    (x : Spec (.of A) ⟶ Limits.pullback p (ξ k K))
    (w : Spec (.of B) ⟶ Limits.pullback p (ξ k M))
    (hc : Nat.Coprime (Module.finrank k K) (Module.finrank k M))
    (hK : HasReciprocityImage (Limits.pullback.snd p (ξ k K)) x)
    (hM : HasReciprocityImage (Limits.pullback.snd p (ξ k M)) w) :
    HasReciprocityImage p z := by
  have : Module.Finite k K := .of_finite
  exact ⟨denseRange_reciprocity_of_coprime_extensions p z K M x w hc hK.dense hM.dense,
    finite_abelianArithmetic_ker_of_finiteEtale p z _ x (Limits.pullback.fst p (ξ k K))
      Limits.pullback.condition hK.finite⟩

end HigherDimensionalClassFieldTheory.HasReciprocityImage
