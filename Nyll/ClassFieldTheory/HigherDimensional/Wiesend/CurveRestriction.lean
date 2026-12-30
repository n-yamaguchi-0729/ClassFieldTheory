/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGenericPoint
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic

/-! # Extension of characters across the boundary of a curve -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend


variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {U Y : Scheme.{u}} [IsIntegral U] [IsIntegral Y]
    (c : U ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (j : U ⟶ Y) [IsOpenImmersion j] (hj : j ≫ d = c)

/-- Every integral-degree class lifts to the open curve. -/
theorem surjective_curvePush_open : Function.Surjective (curvePush c d j hj) := by
  let x := U.algClosedPointHom (Classical.arbitrary U)
  let y := x ≫ j
  have := Smooth.isNormalIntegral_of_isIntegral d
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  have : QuasiCompact (j ≫ d) := by rw [hj]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp j d
  intro a
  obtain ⟨g, hg⟩ := abelianFundamentalGroupHom_surjective_of_preimmersion x y j
    (curveArtin d y a).toMul
  have hu : degreeObstruction c x (Additive.ofMul g) = 0 := by
    change ClassFormation.degreeModInt (profiniteDegree c x g).toAdd = 0
    rw [ClassFormation.degreeModInt_eq_zero_iff]
    let b := (curveEquiv d).symm a
    refine ⟨degree d b, Eq.symm ((profiniteDegree_eq_intCast c x g _).mpr ?_)⟩
    rw [← abelianArithmetic_map c x d y j hj, hg]
    have he : curveArtin d y a = reciprocity d y b := by
      rw [← curveEquiv_reciprocity, ContinuousAddEquiv.apply_symm_apply]
    rw [he]
    exact (profiniteDegree_eq_intCast d y _ _).mp (profiniteDegree_reciprocity d y b)
  obtain ⟨b, hb⟩ := ((curve_geometricSequence c x).exact _).mp hu
  refine ⟨curveEquiv c b, injective_curveArtin d y (Additive.toMul.injective ?_)⟩
  rw [← curveArtin_push c x d j hj y, curveEquiv_reciprocity, hb]
  exact hg

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : CurveClasses c →+ T)

include ht hj in
/-- A torsion character killing all ordinary units at infinity is the
restriction of a character of the proper fundamental group. -/
theorem exists_proper_curve_character [IsProper d] (h : curveUnits c ≤ φ.ker)
    (z : Spec (.of Ω) ⟶ Y) :
    ∃ χ : π₁ᵉᵗ(z) →ₜ* Multiplicative T,
      (∀ g, (χ g).toAdd ∈ φ.range) ∧
      ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ U) (g : π₁ᵉᵗ(z)),
        IsFieldFrobenius z (x ≫ j) g →
          (χ g).toAdd = φ (curveEquiv c (fieldClass c x)) := by
  let b := curvePush c d j hj
  have hs := surjective_curvePush_open c d j hj
  have hk : b.ker ≤ φ.ker := by
    rw [curvePush_completion_ker c d j hj]
    exact h
  let ψ := b.liftOfSurjective hs ⟨φ, hk⟩
  have he (a) : ψ (b a) = φ a := b.liftOfRightInverse_comp_apply _ _ _ a
  have := discrete_curveClasses d
  obtain ⟨θ, ⟨hθ, eq⟩, _⟩ :=
    existsUnique_curveCharacter d z ht ψ continuous_of_discreteTopology
  let u : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative T :=
    ⟨θ.toMultiplicativeRight, hθ⟩
  refine ⟨u.comp (TopologicalAbelianization.mkₜ _), ?_, ?_⟩
  · intro g
    apply (dense_curveArtin d z).induction_on (p := fun t => θ t ∈ φ.range)
      (Additive.ofMul (TopologicalAbelianization.mk _ g))
    · exact (isClosed_discrete (φ.range : Set T)).preimage hθ
    · intro a
      obtain ⟨t, rfl⟩ := hs a
      exact ⟨t, (he t).symm.trans (DFunLike.congr_fun eq _).symm⟩
  · intro F _ _ x g hg
    have := LocallyOfFiniteType.jacobsonSpace c
    have := LocallyOfFiniteType.jacobsonSpace d
    have := ZeroCycle.isFinite_fieldPoint c x
    change θ (Additive.ofMul (TopologicalAbelianization.mk _ g)) = _
    rw [hg.abelian, ← artin_fieldPoint d z (x ≫ j), ← curveArtin_curveCycles,
      ← AddMonoidHom.comp_apply, eq, ZeroCycle.fieldPoint_comp, ← curvePush_cycles c d j hj,
      he, ← curveEquiv_cycles]
    rfl

end HigherDimensionalClassFieldTheory.Wiesend
