/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformArithmeticTrivialization
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # One étale trivialization on an open family of curves -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.ProC.OpenNormalSubgroup
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral X] [IsNormal X] [Nonempty A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0)

include hs ht in
/-- Refine a geometric trivializer on the proper family once, then
restrict to its open. The same étale map kills every normalized
bounded character with unramified vertical restrictions. -/
theorem exists_uniform_vertical_cover (n : ℕ)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n) :
    ∃ (D : Scheme.{u}) (a : D ⟶ A), IsIntegral D ∧ Etale a ∧ QuasiCompact a ∧
      ∀ θ : Classes (j ≫ f ≫ r) →+ T,
        (∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreUnits r f j θ w) →
        (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
          θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0) →
        (∀ b, n • θ b = 0) →
        ∀ {E : Type u} [Field E] [Finite E] (y : Spec (.of E) ⟶ D),
          θ (fieldClass (j ≫ f ≫ r) (y ≫ a)) = 0 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨W, hW, -, hw⟩ := exists_uniform_arithmetic_trivializer.{u, v} f (s ≫ j) n V h
  have := connectedSpace_left_of_isConnected W
  let e : W.left ⟶ X := W.hom
  have : IsFiniteEtale e := W.prop
  have := (f ≫ r).arithmetic_locallyNoetherian
  have := (normal_cover W).1
  have : Surjective e := IsFiniteEtale.surjective e
  let m := Limits.pullback.fst j e
  let l := Limits.pullback.snd j e
  obtain ⟨a, _⟩ := m.surjective (Classical.arbitrary A)
  have : Nonempty ↥(Limits.pullback j e) := ⟨a⟩
  refine ⟨_, m, isIntegral_of_isOpenImmersion l, inferInstance, inferInstance, ?_⟩
  intro θ hu hσ hn E _ _ y
  let t := y ≫ m
  obtain ⟨Y, _, q, _, _, _, i, u, x, χ, g, hi, hv, hv', hx, hχ, hr, ha, he⟩ :=
    exists_open_fibre_character r f j θ ht s hs t (hu _) (hσ _)
  have hm (a) : χ a ^ n = 1 := by
    obtain ⟨b, hb⟩ := hr a
    exact Multiplicative.toAdd.injective
      ((toAdd_pow _ _).trans ((congrArg (n • ·) hb).trans (hn _)))
  let z := ξ E (AlgebraicClosure E) ≫ u
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber (z ≫ i)) W
  have hg := ha.map i
  have hl : (y ≫ l) ≫ e = x ≫ i := by
    rw [hx, Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
  have hδ := quotientProj_eq_one_iff.mpr
    ((hg.mem_stabilizer_iff_lift W v).mpr ⟨y ≫ l, hl⟩)
  obtain ⟨b, hb⟩ := exists_fixed_of_fieldFrobenius_quotient_eq_one
    (z ≫ i) W v i z x _ hg hδ g ha
  have h1 := hw ((t ≫ j) ≫ f) q i hi u hv hv' (AlgebraicClosure E)
    (Multiplicative T) χ hm hχ b g hb
  exact he.symm.trans (congrArg Multiplicative.toAdd h1)

include hs ht hσ in
/-- A bounded character is killed after an étale change. -/
theorem etaleTrivial_of_vertical_cover
    (hu : ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreUnits r f j θ w)
    (n : ℕ) (hn : ∀ b, n • θ b = 0)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n) :
    EtaleTrivial (j ≫ f ≫ r) θ := by
  obtain ⟨D, a, hD, ha, _, he⟩ := exists_uniform_vertical_cover r f j s hs ht n V h
  exact ⟨D, a, hD, ha, he θ hu hσ hn⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
