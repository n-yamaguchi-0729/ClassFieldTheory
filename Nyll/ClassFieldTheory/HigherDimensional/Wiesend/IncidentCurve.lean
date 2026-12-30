/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFactorization
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PointDensity
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
import Nyll.SchemeTheory.Cycles.Zero.ClosedFibres
import StacksFrontier.AlgebraicGeometry.Limits.ClosedImmersionModel
import Nyll.SchemeTheory.Morphisms.QuasiFiniteImage

/-! # A curve with an unextended branch through a given point -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E K : Type u} [Field k] [Field E] [Field K] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Close up a quasi-finite normal curve and lift it to the normalization
of its closure. It suffices to know its dimension, even if the local curve
is given over a larger residue field. -/
theorem exists_normalized_closure [IsIntegral Y] [IsNormal Y] (i : Y ⟶ X)
    [LocallyOfFiniteType i] [LocallyQuasiFinite i] [QuasiCompact i]
    (hd : topologicalKrullDim Y = 1) :
    ∃ (C : ClosedCurve p) (f : Y ⟶ C.normalized), f ≫ C.inclusion = i := by
  have : IsIntegral i.image := isIntegral_image_of_isIntegral i
  have he := topologicalKrullDim_image_quasiFinite p i
  exact exists_lift_normalized p i
    { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := he.trans hd }

/-- An integral normal open neighbourhood in a smooth curve over a field. -/
theorem exists_integral_open_through (q : Y ⟶ Spec (.of K))
    [SmoothOfRelativeDimension 1 q] (u : Spec (.of E) ⟶ Y) :
    ∃ (U : Y.Opens) (v : Spec (.of E) ⟶ U.toScheme), IsIntegral U.toScheme ∧
      IsNormal U.toScheme ∧ topologicalKrullDim U.toScheme = 1 ∧ v ≫ U.ι = u := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  obtain ⟨U, hu, hi⟩ := Smooth.exists_isOpen_isIrreducible_nhd q (u default)
  have : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace hi
  have : IsIntegral U.toScheme := isIntegral_of_smooth_of_preconnectedSpace (U.ι ≫ q)
  have := Smooth.isNormalIntegral_of_isIntegral (U.ι ≫ q)
  have : SmoothOfRelativeDimension 1 (U.ι ≫ q) := smoothOfRelativeDimension_comp 0 1 U.ι q
  have h : Set.range u ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact ⟨⟨_, hu⟩, rfl⟩
  refine ⟨U, IsOpenImmersion.lift U.ι u h, inferInstance, IsNormalIntegral.isNormal _, ?_,
    IsOpenImmersion.lift_fac _ _ _⟩
  simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ q) 1

variable [Finite E] [IsIntegral X] [Smooth p]

/-- Through any finite-field-valued point of a positive dimensional smooth
variety there is a normalized closed curve with a point over exactly the
given field. In particular this holds over the original residue field. -/
theorem exists_incident_curve (hd : 0 < topologicalKrullDim X) (x : Spec (.of E) ⟶ X) :
    ∃ (C : ClosedCurve p) (y : Spec (.of E) ⟶ C.normalized), y ≫ C.inclusion = x := by
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  cases n with
  | zero =>
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension p 0, Nat.cast_zero] at hd
    exact (lt_irrefl _ hd).elim
  | succ n =>
    obtain ⟨Y, W, j, r, t, _, _, _, _, _, _, _, _, hx⟩ :=
      exists_smooth_curve_chart p n (x default)
    have hx' : Set.range x ⊆ Set.range j := by
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a default]
    let v := IsOpenImmersion.lift j x hx'
    have : Smooth t := SmoothOfRelativeDimension.smooth n _
    have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
    have := LocallyOfFiniteType.jacobsonSpace t
    have := ZeroCycle.isFinite_fieldPoint t (v ≫ r)
    let b : closedPoints W := (v ≫ r).onClosedPoints ⟨default, isClosed_singleton⟩
    have := r.isClosedImmersion_fiberι_of_closedPoint b
    have hr : Set.range v ⊆ Set.range (r.fiberι b.val) := by
      rw [Scheme.Hom.range_fiberι]
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a default]
      exact rfl
    obtain ⟨u, hu⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset _ v hr
    let q : r.fiber b.val ⟶ Spec (.of (W.residueField b.val)) := r.fiberToSpecResidueField b.val
    have : SmoothOfRelativeDimension 1 q := inferInstanceAs
      (SmoothOfRelativeDimension 1 (Limits.pullback.snd r (W.fromSpecResidueField b.val)))
    obtain ⟨U, w, _, _, hU, hw⟩ := exists_integral_open_through q u
    have := LocallyOfFiniteType.isLocallyNoetherian p
    have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
    have : IsAffine (r.fiber b.val) := isAffine_of_isAffineHom (r.fiberι b.val)
    have : IsLocallyNoetherian (r.fiber b.val) := LocallyOfFiniteType.isLocallyNoetherian q
    have : IsNoetherian (r.fiber b.val) := ⟨⟩
    obtain ⟨C, f, hf⟩ := exists_normalized_closure p (U.ι ≫ r.fiberι b.val ≫ j) hU
    refine ⟨C, w ≫ f, ?_⟩
    rw [Category.assoc, hf, ← Category.assoc, hw, ← Category.assoc, hu]
    exact IsOpenImmersion.lift_fac _ _ _

end HigherDimensionalClassFieldTheory.Wiesend
