/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformArithmeticTrivialization
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # Uniform trivialization of bounded covering data along a curve family -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.ProC.OpenNormalSubgroup
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral X] [IsNormal X] [Nonempty A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A}

include hs r in
omit [QuasiCompact r] [QuasiCompact j] in
theorem exists_data_vertical_cover (n : ℕ)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n)
    (hp : D.HasPoints) (ht : (D.pull s).Trivial) (hn : D.Exponent n)
    (hu : ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreLabel f j D w 1) :
    ∃ (B : Scheme.{u}) (a : B ⟶ A), IsIntegral B ∧ Etale a ∧ QuasiCompact a ∧
      (D.pull a).Trivial := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  obtain ⟨W, hW, -, hw⟩ := exists_uniform_arithmetic_trivializer.{u, u + 1} f (s ≫ j) n V h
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
  intro E _ _ y
  let t := y ≫ m
  obtain ⟨Y, _, q, _, _, _, i, u, x, Q, _, _, _, χ, g, hi, hv, hv', hx, hχ, ha, he, hm, -⟩ :=
    exists_data_fibre_character r f j D s hs hp ht t (hu _)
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
    Q χ (hm n hn) hχ b g hb
  exact (hp.one_iff t).mp ((he 1).mpr (by rw [pow_one, h1]))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
