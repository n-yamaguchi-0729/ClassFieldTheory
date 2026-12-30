/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalUnits
public import Nyll.SchemeTheory.Morphisms.ConstantCurveExtension
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ContractedCurve
import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnitMap
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # It suffices to test vertical units on normalized closed curves -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


variable {k : Type u} [Field k] [Finite k] {X R C : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes p →+ T) (hθ : Continuous θ) (g : X ⟶ R)

include hθ in
/-- A curve contracted to a point contributes only its degree.
Otherwise the normalization of its closure is still vertical, and
ordinary units transfer to ordinary units there. -/
theorem verticalUnits_of_normalizations [JacobsonSpace R] [LocallyOfFiniteType g]
    (h : ∀ D : ClosedCurve p, (Set.range (D.inclusion ≫ g)).Subsingleton →
      curveUnits D.base ≤ (θ.comp (fromCurve p D)).ker) : VerticalUnits p θ g := by
  intro C c _ _ i _ hi hv
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace c
  have he (u : CurveClasses c →+ Classes p) (hu : Continuous u)
      (he : ∀ a, u (curveCycles c a) = cycles p (ZeroCycle.push i a)) :
      restrictCurve p θ c i hi = θ.comp u := by
    apply curve_hom_ext c (continuous_restrictCurve p θ hθ c i hi) (hθ.comp hu)
    intro a
    rw [AddMonoidHom.comp_apply, he, ← curveEquiv_cycles]
    change θ (mapClasses c p i hi ((curveEquiv c).symm _)) = _
    rw [ContinuousAddEquiv.symm_apply_apply, mapClasses_cycles]
  by_cases hn : (Set.range i).Subsingleton
  · obtain ⟨u, hu, hk, ha⟩ := exists_contracted_transfer c p i hi hn
    rw [he u hu ha]
    intro a ha
    exact (congrArg θ (AddMonoidHom.mem_ker.mp (hk (curveUnits_le_ker c ha)))).trans
      (map_zero θ)
  have hd := (inferInstance : IsCurve k c).topologicalKrullDim_eq_one
  have := LocallyOfFiniteType.isLocallyNoetherian c
  have := QuasiCompact.compactSpace_of_compactSpace c
  have : IsNoetherian C := ⟨⟩
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal C
  have := i.locallyQuasiFinite_of_nonconstant_curve hd.le hn
  have : QuasiCompact (i ≫ p) := by rw [hi]; infer_instance
  have : QuasiCompact i := QuasiCompact.of_comp i p
  obtain ⟨D, j, hj⟩ := exists_normalized_closure p i hd
  have : LocallyOfFiniteType (j ≫ D.inclusion) := by rw [hj]; infer_instance
  have := locallyOfFiniteType_of_comp j D.inclusion
  have hb : j ≫ D.base = c := by
    rw [← D.inclusion_base, ← Category.assoc, hj, hi]
  have : IsDominant j := by
    apply j.isDominant_of_nonconstant_to_curve
      (inferInstance : IsCurve k D.base).topologicalKrullDim_eq_one.le
    intro ht
    apply hn
    rw [← hj]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact congrArg D.inclusion (ht (Set.mem_range_self x) (Set.mem_range_self y))
  have hv' : (Set.range (D.inclusion ≫ g)).Subsingleton := by
    apply j.subsingleton_range_of_dominant
    rwa [← Category.assoc, hj]
  have := LocallyOfFiniteType.jacobsonSpace D.base
  let u := (fromCurve p D).comp (curvePush c D.base j hb)
  have hu : Continuous u := (continuous_fromCurve p D).comp (continuous_curvePush _ _ _ _)
  have ha (a : ZeroCycle C) : u (curveCycles c a) = cycles p (ZeroCycle.push i a) := by
    have hpush {r s : C ⟶ X} [LocallyOfFiniteType r] [LocallyOfFiniteType s]
        (e : r = s) : ZeroCycle.push r = ZeroCycle.push s := by subst s; rfl
    unfold u
    rw [AddMonoidHom.comp_apply, curvePush_cycles, fromCurve_cycles, ← hpush hj,
      ZeroCycle.push_comp]
    rfl
  rw [he u hu ha]
  exact fun _ ha => h D hv' (curveUnits_le_comap_curvePush c D.base j hb ha)

end HigherDimensionalClassFieldTheory.Wiesend
