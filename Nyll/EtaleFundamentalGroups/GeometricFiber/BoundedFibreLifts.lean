/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedSection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusStabilizer
public import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup.FiberComparison

/-! # Testing a bounded representation at two rational points of a fibre -/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.ProC.OpenNormalSubgroup
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} [IsIntegral X] [IsIntegral T]
    {k : Type u} [Field k] [Finite k]

/-- A point and the value of the section lift to the same Galois cover.
If the cover kills the bounded geometric quotients, every bounded
representation trivial on the section kills the Frobenius of the point. -/
theorem bounded_frobenius_eq_one_of_lifts (f : X ⟶ S) [GeometricallyConnected f]
    (V : FiniteEtale X) [IsGalois V] (n : ℕ) (w : Spec (.of k) ⟶ S)
    (p : T ⟶ Spec (.of k)) [IsProper p] [GeometricallyConnected p]
    (i : T ⟶ X) (hi : IsPullback i p f w)
    (r : Spec (.of k) ⟶ T) (hr : r ≫ p = 𝟙 _)
    (x : Spec (.of k) ⟶ T)
    (hu : ∃ u : Spec (.of k) ⟶ V.left, u ≫ V.hom = r ≫ i)
    (hx : ∃ v : Spec (.of k) ⟶ V.left, v ≫ V.hom = x ≫ i)
    (h : ∀ t : GeometricPoint S,
      TrivializesBoundedQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n)
    {A : Type (u + 1)} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (hA : Nat.card A ≤ n) :
    let b := ξ k (AlgebraicClosure k)
    ∀ χ : π₁ᵉᵗ(b ≫ r) →ₜ* A, χ.comp (fundamentalGroupHom r b) = 1 →
      ∀ γ, IsFieldFrobenius (b ≫ r) x γ → χ γ = 1 := by
  intro b χ hχ γ hγ
  let t := algebraicClosureGeometricPoint k (AlgebraicClosure k)
  let z := b ≫ r
  have hgeom := TrivializesBoundedQuotients.of_fibre_square f V w p i hi t (h (t.map w))
  obtain ⟨a⟩ := nonempty_fiber_of_isConnected (fiber (z ≫ i)) V
  let P := quotientProj (galoisPointStabilizer V (z ≫ i) a)
  let ρ := P.comp (fundamentalGroupHom i z)
  have hs : ρ.comp (fundamentalGroupHom r b) = 1 :=
    comp_eq_one_of_fieldFrobenius r _ ρ (fun g hg =>
      quotientProj_eq_one_iff.mpr (((hg.map i).mem_stabilizer_iff_lift V a).mpr hu))
  let e := (pullbackFiberIso i z).hom.app V
  obtain ⟨v, hv⟩ : ∃ v : (fiber z).obj ((pullback i).obj V), e v = a :=
    (ConcreteCategory.bijective_of_isIso e).surjective a
  have hfix (g : π₁ᵉᵗ(z)) (hg : ρ g = 1) : g • v = v := by
    apply (ConcreteCategory.bijective_of_isIso e).injective
    refine (pullbackFiberIso_hom_fundamentalGroupHom_apply i z g V v).trans ?_
    rw [show (pullbackFiberIso i z).hom.app V v = a from hv]
    exact quotientProj_eq_one_iff.mp hg
  apply bounded_map_eq_one_of_geometric_trivialization (AlgebraicClosure k) p r hr
    ((pullback i).obj V) n hgeom χ hA hχ v γ
  · exact hfix γ (quotientProj_eq_one_iff.mpr (((hγ.map i).mem_stabilizer_iff_lift V a).mpr hx))
  · exact hfix _ (DFunLike.congr_fun hs _)

end AlgebraicGeometry.FiniteEtale
