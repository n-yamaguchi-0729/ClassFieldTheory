/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RadicalFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenFamilyTrivialization
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.EtaleReciprocity
public import Nyll.SchemeTheory.Morphisms.ArithmeticSplitBoundary
import Nyll.EtaleFundamentalGroups.GeometricFiber.CurveFamilyTrivialization

/-! # Uniform trivialization on an arithmetic chart with boundary roots -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A Y B V : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) (hpow : ∀ a, n • θ a = 0)
    [IsIntegral B] (b : B ⟶ S) [Etale b]
    (g : Y ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    (l : V ⟶ Y) [IsOpenImmersion l] [QuasiCompact l]
    (e : V ⟶ A) [Etale e] (he : e ≫ j ≫ f = l ≫ g ≫ b)
    (hr : BoundaryRoots f j (e ≫ j) n) (s : B ⟶ V) (hs : s ≫ l ≫ g = 𝟙 B)

include ht hθ hn hpow he hr hs in
/-- Shrink only after killing the new section. The cover chosen
on the proper family then controls all the open vertical fibres. -/
theorem etaleTrivial_of_rooted_section (hB : IsRegular B) [NeZero n]
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s ≫ e)) = 0) :
    EtaleTrivial (j ≫ f ≫ r) θ := by
  obtain ⟨U, hU, ha, _, W, _, hw⟩ :=
    FiniteEtale.exists_uniform_trivializer_of_proper_smooth_curve g n
  have : IsAffine U.toScheme := ha
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  let d := pullback.fst U.ι g
  let i := pullback.snd U.ι g
  let m := pullback.snd l i
  let a := pullback.fst l i
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift g l
    (IsPullback.of_hasPullback U.ι g).flip (U.ι ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 _
  have := isNormal_of_isRegular _ (isRegular_of_smooth d inferInstance (hB.restrict U))
  let q := U.ι ≫ b ≫ r
  have hx : (a ≫ e) ≫ j ≫ f = (m ≫ d) ≫ U.ι ≫ b := by
    unfold a m d i
    rw [Category.assoc, he, ← Category.assoc, pullback.condition, Category.assoc,
      ← Category.assoc (pullback.snd U.ι g), ← pullback.condition, Category.assoc,
      Category.assoc]
  have hr' : BoundaryRoots f j ((a ≫ e) ≫ j) n := by
    rw [Category.assoc]
    exact hr.precomp a
  apply EtaleTrivial.of_map (m ≫ d ≫ q) (j ≫ f ≫ r) θ (a ≫ e)
  refine etaleTrivial_of_vertical_cover q d m t ht₁ ht _ ?_
    (fun w => fibreUnits_of_boundary_roots r f j ht θ hθ hn hpow (U.ι ≫ b) q d m
      (a ≫ e) (.of_etale hx) hr' w) n (fun x => hpow _) W hw
  intro F _ _ w
  have ht' : t ≫ a = U.ι ≫ s := ht₂
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc, ← Category.assoc t,
    ht', Category.assoc, ← Category.assoc w]
  exact hσ (w ≫ U.ι)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
