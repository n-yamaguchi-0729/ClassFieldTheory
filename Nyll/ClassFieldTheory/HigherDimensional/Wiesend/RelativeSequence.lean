/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeComponent

/-! # Exactness for relative tame reciprocity over a finite field -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral


open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian ClassFormation

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] [IsSeparated p] [QuasiCompact p] (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

local notation "G" => RelativeAbelian p g z
local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g
local notation "d₀" => relativeDegree p g
local notation "ρ" => relativeReciprocity p g z
local notation "δ" => relativeProfiniteDegree p g z
local notation "δₐ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (relativeProfiniteDegree p g z))
local notation "D" => AddSubgroup.connectedComponentOfZero (RelativeClasses p g)
local notation "D₀" =>
  AddSubgroup.connectedComponentOfZero (AddMonoidHom.ker (relativeDegree p g))

/-- The image of the geometric part contains an open subgroup. One
horizontal curve suffices and the curve need not be closed in the
total space. -/
theorem relative_open_image (h : HasOpenRelativeCurve p z g (toRelative p g z)) :
    ∃ V : OpenAddSubgroup (δₐ).ker,
      V.toAddSubgroup ≤ (relativeReciprocityZero p g z).range := by
  obtain ⟨C, _, c, i, _, _, _, hi, _, L, _, _, w, ho⟩ := h
  have := SmoothOfRelativeDimension.isCurve c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := locallyOfFiniteType_of_comp i p
  let u := (toRelative p g z).comp (abelianFundamentalGroupHom w i z)
  let V : OpenAddSubgroup (Additive G) := ⟨u.toMonoidHom.toAdditive.range, ho⟩
  refine ⟨OpenAddSubgroup.comap (δₐ).ker.subtype continuous_subtypeVal V, ?_⟩
  intro x hx
  obtain ⟨b, hb⟩ : ∃ b, toRelative p g z (abelianFundamentalGroupHom w i z b) =
      x.val.toMul := hx
  have hx0 : (δ x.val.toMul).toAdd = ((0 : ℤ) : ZHat) := by
    rw [Int.cast_zero]
    exact x.property
  rw [← hb, relativeProfiniteDegree_toRelative, profiniteDegree_eq_intCast,
    abelianArithmetic_map c w p z i hi, ← profiniteDegree_eq_intCast] at hx0
  have hm : degreeObstruction c w (Additive.ofMul b) = 0 :=
    (degreeModInt_eq_zero_iff _).mpr ⟨0, hx0.symm⟩
  obtain ⟨a, ha⟩ := ((curve_geometricSequence c w).exact _).mp hm
  have hd : degree c a = 0 := by
    apply zHat_intCast_injective
    rw [← profiniteDegree_reciprocity c w, ha]
    exact hx0
  have ht : q (mapClasses c p i hi a) ∈ (d₀).ker :=
    (degree_mapClasses c p i hi a).trans hd
  refine ⟨⟨_, ht⟩, Subtype.ext (Additive.toMul.injective ?_)⟩
  change toRelative p g z (reciprocity p z (mapClasses c p i hi a)).toMul = x.val.toMul
  rw [← reciprocity_mapClasses c p i hi w z, ha]
  exact hb

/-- The geometric exact sequence, component quotient in degree zero and
the open subgroup correspondence from one generically smooth map to
a smooth curve. -/
theorem relative_sequence (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (hs : ∃ V : X.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g)) :
    RelativeSequence p g z ∧ RelativeCorrespondence p g z := by
  have h := relative_criterion p z g _ (verticalTarget_relative p g d hg z) d hg hs
  have hc := relative_correspondence_of_criterion p g z h d hg
  obtain ⟨V, hv⟩ := relative_open_image p g z (hasOpenRelativeCurve p g z h)
  exact ⟨hc.of_open_image V hv, hc⟩

end HigherDimensionalClassFieldTheory.Wiesend
