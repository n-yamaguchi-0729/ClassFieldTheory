/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.EtaleTrivialization
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibreCharacter
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformArithmeticTrivialization
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Killing bounded characters by one cover of a pointed curve family -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.ProC.OpenNormalSubgroup
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S : Scheme.{u}} [IsIntegral X]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (f ≫ r) →+ T) (hθ : Continuous θ)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (f ≫ r) (w ≫ s)) = 0)

include hs ht hθ hσ in
/-- A cover trivializing bounded geometric characters can be refined to
a single cover on which all arithmetic values of the character vanish. -/
theorem etaleTrivial_of_uniform_cover (n : ℕ) (hn : ∀ b, n • θ b = 0)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n) :
    EtaleTrivial (f ≫ r) θ := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨W, hW, -, hw⟩ := exists_uniform_arithmetic_trivializer.{u, v} f s n V h
  have := connectedSpace_left_of_isConnected W
  let j : W.left ⟶ X := W.hom
  have : IsFiniteEtale j := W.prop
  refine ⟨W.left, j, isIntegral_of_smooth_of_preconnectedSpace (j ≫ f ≫ r),
    inferInstance, ?_⟩
  intro E _ _ y
  let t := y ≫ j
  obtain ⟨Y, _, q, _, _, _, i, u, x, χ, a, hi, hu, hu', hx, hχ, hv, ha, he⟩ :=
    exists_fibre_character r f s hs ht θ hθ hσ t
  have hm (g) : χ g ^ n = 1 := by
    obtain ⟨b, hb⟩ := hv g
    exact Multiplicative.toAdd.injective
      ((toAdd_pow _ _).trans ((congrArg (n • ·) hb).trans (hn _)))
  let z := ξ E (AlgebraicClosure E) ≫ u
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber (z ≫ i)) W
  have hg := ha.map i
  have hδ := quotientProj_eq_one_iff.mpr
    ((hg.mem_stabilizer_iff_lift W v).mpr ⟨y, hx.symm⟩)
  obtain ⟨b, hb⟩ := exists_fixed_of_fieldFrobenius_quotient_eq_one
    (z ≫ i) W v i z x _ hg hδ a ha
  have h1 := hw (t ≫ f) q i hi u hu hu' (AlgebraicClosure E) (Multiplicative T) χ hm hχ b a hb
  exact he.symm.trans (congrArg Multiplicative.toAdd h1)

end HigherDimensionalClassFieldTheory.Wiesend
