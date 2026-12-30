/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveDensity
public import Nyll.ProCGroups.Abelian.DegreeEmbedding
public import Nyll.SchemeTheory.Cycles.Zero.Degree

/-! # Continuous pushforward of unrestricted curve classes

The pair consisting of Artin and degree is a closed embedding. Thus
the map on divisors extends uniquely by density and also determines
the map on every local factor at infinity.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian Topology

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k L M : Type u} [Field k] [Finite k] [Field L] [IsSepClosed L]
    [Field M] [IsSepClosed M] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)
local notation "ηY" => Y.genericExtensionMorphism (SeparableClosure Y.functionField)

variable (z : Spec (.of L) ⟶ X)

/-- Curve reciprocity in the additive coordinates of the presentation. -/
def curveArtin : CurveClasses c →+ Additive (TopologicalAbelianization π₁ᵉᵗ(z)) :=
  (exists_curveArtin c z).choose

theorem continuous_curveArtin : Continuous (curveArtin c z) :=
  (exists_curveArtin c z).choose_spec.1

theorem injective_curveArtin : Function.Injective (curveArtin c z) :=
  (exists_curveArtin c z).choose_spec.2.1

theorem dense_curveArtin : DenseRange (curveArtin c z) :=
  (exists_curveArtin c z).choose_spec.2.2.1

@[simp]
theorem curveArtin_curveCycles (a : ZeroCycle X) : curveArtin c z (curveCycles c a) = artin c z a :=
  DFunLike.congr_fun (curveArtin_cycles c z _ (exists_curveArtin c z).choose_spec.2.2.2) a

/-- The correct topology uses the degree with discrete target. -/
theorem isClosedEmbedding_curvePair :
    IsClosedEmbedding ((curveArtin c z).prod (curveDegree c)) := by
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  exact isClosedEmbedding_with_degree _ (continuous_curveArtin c z) (injective_curveArtin c z)
    _ (continuous_curveDegree c) (isCompact_curveDegree_ker c)

theorem curveDegree_cycles :
    (curveDegree c).comp (curveCycles c) = ZeroCycle.degree c := by
  apply ZeroCycle.hom_ext
  intro x
  rw [AddMonoidHom.comp_apply, curveCycles_point, curveDegree_point, ZeroCycle.degree_point]

theorem curve_hom_ext {B : Type*} [AddCommGroup B] [TopologicalSpace B] [T2Space B]
    {f g : CurveClasses c →+ B} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ a, f (curveCycles c a) = g (curveCycles c a)) : f = g :=
  DFunLike.coe_injective ((curveCycles_dense c).equalizer hf hg (funext he))

variable (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (i : X ⟶ Y) [LocallyOfFiniteType i] (h : i ≫ d = c)

include h in
/-- Extension of divisor pushforward exists also for nonproper curves
and is continuous for the unrestricted topology. -/
theorem exists_curvePush :
    let := LocallyOfFiniteType.jacobsonSpace d
    ∃ f : CurveClasses c →+ CurveClasses d, Continuous f ∧
      ∀ a, f (curveCycles c a) = curveCycles d (ZeroCycle.push i a) := by
  intro jac
  let θ := abelianFundamentalGroupHom η i ηY
  let g := (θ.toMonoidHom.toAdditive.comp (curveArtin c η)).prod (curveDegree c)
  have hc : Continuous g :=
    (θ.continuous.comp (continuous_curveArtin c η)).prodMk (continuous_curveDegree c)
  let u := (curveCycles d).comp (ZeroCycle.push i)
  let P := (curveArtin d ηY).prod (curveDegree d)
  have he (a : ZeroCycle X) : g (curveCycles c a) = P (u a) := by
    apply Prod.ext
    · change θ.toMonoidHom.toAdditive (curveArtin c η (curveCycles c a)) =
        curveArtin d ηY (curveCycles d (ZeroCycle.push i a))
      rw [curveArtin_curveCycles, curveArtin_curveCycles]
      exact congrArg Additive.ofMul (artin_push c η d ηY i a)
    · change curveDegree c (curveCycles c a) = curveDegree d (curveCycles d (ZeroCycle.push i a))
      rw [show curveDegree c (curveCycles c a) = _ from DFunLike.congr_fun (curveDegree_cycles c) a,
        show curveDegree d (curveCycles d _) = _ from DFunLike.congr_fun (curveDegree_cycles d)
          (ZeroCycle.push i a)]
      have he := DFunLike.congr_fun (ZeroCycle.degree_push i d) a
      rw [h] at he
      exact he.symm
  obtain ⟨f, ⟨hf, hu, _⟩, _⟩ := existsUnique_lift_of_dense (curveCycles c) (curveCycles_dense c)
    u P (isClosedEmbedding_curvePair d ηY) g hc he
  exact ⟨f, hf, hu⟩

/-- Pushforward extending the residue-weighted divisor map. -/
def curvePush : CurveClasses c →+ CurveClasses d :=
  let := LocallyOfFiniteType.jacobsonSpace d
  (exists_curvePush c d i h).choose

theorem continuous_curvePush : Continuous (curvePush c d i h) :=
  (exists_curvePush c d i h).choose_spec.1

theorem curvePush_cycles (a : ZeroCycle X) :
    let := LocallyOfFiniteType.jacobsonSpace d
    curvePush c d i h (curveCycles c a) = curveCycles d (ZeroCycle.push i a) :=
  (exists_curvePush c d i h).choose_spec.2 a

/-- The homomorphism of fundamental groups computes the pushforward
on the whole group, including at the omitted places. -/
theorem curveArtin_push (y : Spec (.of M) ⟶ Y) (a : CurveClasses c) :
    abelianFundamentalGroupHom z i y (curveArtin c z a).toMul =
      (curveArtin d y (curvePush c d i h a)).toMul := by
  let θ := abelianFundamentalGroupHom z i y
  have := LocallyOfFiniteType.jacobsonSpace d
  have he : (fun b ↦ θ (curveArtin c z b).toMul) =
      (fun b ↦ (curveArtin d y (curvePush c d i h b)).toMul) := by
    apply (curveCycles_dense c).equalizer
      (θ.continuous.comp (continuous_curveArtin c z))
      ((continuous_curveArtin d y).comp (continuous_curvePush c d i h))
    funext b
    change θ (curveArtin c z (curveCycles c b)).toMul =
      (curveArtin d y (curvePush c d i h (curveCycles c b))).toMul
    rw [curvePush_cycles, curveArtin_curveCycles, curveArtin_curveCycles]
    exact artin_push c z d y i b
  exact congr_fun he a

end HigherDimensionalClassFieldTheory.Wiesend
