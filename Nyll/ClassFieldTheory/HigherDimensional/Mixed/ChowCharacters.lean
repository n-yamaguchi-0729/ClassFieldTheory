/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalChow
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.ProCGroups.Abelian.IntegerCharacters
public import Nyll.SchemeTheory.Cycles.Zero.IntegerRestriction
public import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Detection of integer-valued characters on zero-cycles -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

local notation "P" => IntegerChowZero.classOf p

omit [IsSeparated p] in
/-- Along proper maps the vanishing test at a closed point is unchanged
by allowing a nontrivial finite extension of its residue field. -/
theorem intHom_push_point_iff {Y : Scheme.{u}} (i : Y ⟶ X) [IsProper i]
    (g : IntegerChowZero p →+ ℤ) (y : closedPoints Y) :
    let := p.arithmetic_jacobson
    (g.comp (IntegerChowZero.push (i ≫ p) p i rfl))
      (IntegerChowZero.classOf (i ≫ p) (ZeroCycle.point y)) = 0 ↔
      g (P (ZeroCycle.point (i.onClosedPoints y))) = 0 := by
  intro jac
  rw [AddMonoidHom.comp_apply, IntegerChowZero.push_classOf, ZeroCycle.push_point,
    map_nsmul, map_nsmul, nsmul_eq_mul, mul_eq_zero]
  exact or_iff_right (Int.natCast_ne_zero.mpr (i.residueDegree_pos_of_closed y).ne')

include p in
/-- The normalized horizontal case follows directly from number field
reciprocity, without any regularity assumption on the ambient scheme. -/
theorem finite_chow_horizontal [IsIntegral X] [IsNormal X]
    (hd : topologicalKrullDim X ≤ 1)
    (hn : ¬ IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))) :
    Finite (IntegerChowZero p) := by
  obtain ⟨K, _, _, j, _⟩ := p.exists_horizontal_open hd hn
  let z := X.algClosedPointHom (Classical.arbitrary X)
  have := ((arithmeticSequence_horizontal K j p z).corresponds
    ⟨boundary p, isOpen_boundary p⟩).2
  exact Finite.of_surjective _ (chowEquiv p).surjective

variable {k : Type u} [Field k] [Finite k]

include p in
/-- On a smooth integral vertical scheme a single closed point detects
every integral character, by finiteness of the tame degree kernel. -/
theorem intHom_zero_of_smooth_point [IsIntegral X] (c : X ⟶ Spec (.of k))
    [Smooth c] [QuasiCompact c] [IsSeparated c]
    (g : IntegerChowZero p →+ ℤ) (x : closedPoints X) (hx : g (P (ZeroCycle.point x)) = 0) :
    g = 0 := by
  let z := X.algClosedPointHom (Classical.arbitrary X)
  have := (tame_correspondence c z).sequence.finite
  let a := tameQuotient c (Wiesend.cycles c (ZeroCycle.point x))
  have hd : tameDegree c a ≠ 0 := by
    rw [tameDegree_mk, Wiesend.degree_cycles, ZeroCycle.degree_point]
    exact Int.natCast_ne_zero.mpr (c.residueDegree_pos_of_closed x).ne'
  have he := intHom_zero_of_finite_ker (tameDegree c) a hd (g.comp (tameToChow p c))
    (by rw [AddMonoidHom.comp_apply, tameToChow_cycles, hx])
  apply AddMonoidHom.ext
  intro b
  obtain ⟨u, rfl⟩ := tameToChow_surjective p c b
  exact DFunLike.congr_fun he u

attribute [local instance] IsVariety.toIsIntegral

omit [IsSeparated p] [QuasiCompact p] in
/-- The restriction from a smooth completion kills a point at infinity.
This removes the free part on every nonproper smooth vertical curve. -/
theorem intHom_zero_of_nonproper_curve (c : X ⟶ Spec (.of k)) [IsCurve _ c]
    [SmoothOfRelativeDimension 1 c] (hn : ¬ IsProper c)
    (g : IntegerChowZero p →+ ℤ) : g = 0 := by
  obtain ⟨D, d, j, _, _, _, _, he, _⟩ := exists_smooth_curve_completion c
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have hj : ¬ Surjective j := by
    intro hs
    have : IsIso j := (isIso_iff_isOpenImmersion_and_surjective j).mpr ⟨inferInstance, hs⟩
    exact hn (he ▸ (inferInstance : IsProper (j ≫ d)))
  obtain ⟨x, hx⟩ := IntegerChowZero.exists_point_restrict_eq_zero (d ≫ b) p j hj
  have hg := intHom_zero_of_smooth_point (d ≫ b) d
    (g.comp (IntegerChowZero.restrict (d ≫ b) p j)) x
    (by rw [AddMonoidHom.comp_apply, hx, map_zero])
  apply AddMonoidHom.ext
  intro a
  obtain ⟨u, rfl⟩ := IntegerChowZero.restrict_surjective (d ≫ b) p j a
  exact DFunLike.congr_fun hg u

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
