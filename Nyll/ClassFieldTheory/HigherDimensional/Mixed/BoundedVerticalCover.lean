/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundedFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformArithmeticTrivialization

/-! # Killing bounded nonabelian data by simultaneous lifting -/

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
theorem exists_bounded_vertical_cover (n : ℕ)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesBoundedQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n)
    (ht : (D.pull s).Trivial)
    (hu : ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreExtension f j D w n) :
    ∃ (B : Scheme.{u}) (a : B ⟶ A), IsIntegral B ∧ Etale a ∧ QuasiCompact a ∧
      (D.pull a).Trivial := by
  let d := f ≫ s ≫ j
  obtain ⟨W, hW, ⟨α⟩, ⟨β⟩⟩ := exists_galois_refinement_with_pullback V d
  let c : W.left ⟶ Limits.pullback V.hom d := β.left
  let b := c ≫ Limits.pullback.fst V.hom d
  have hb : b ≫ V.hom = W.hom ≫ d := by
    have hm : c ≫ Limits.pullback.snd V.hom d = W.hom := β.w
    dsimp only [b]
    rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hm]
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
  have ht' : (y ≫ l) ≫ e = t ≫ j := by
    rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc]
  refine splits_of_bounded_fibre_lifts r f j D s hs ht t (hu _) V h
    ⟨(y ≫ l) ≫ b, ?_⟩ ⟨(y ≫ l) ≫ α.left, ?_⟩
  · rw [Category.assoc, hb, ← Category.assoc, show (y ≫ l) ≫ W.hom = _ from ht']
    exact (Category.assoc (t ≫ j) f (s ≫ j)).symm
  · exact (Category.assoc (y ≫ l) α.left V.hom).trans
      ((congrArg ((y ≫ l) ≫ ·) (show α.left ≫ V.hom = W.hom from α.w)).trans ht')

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
