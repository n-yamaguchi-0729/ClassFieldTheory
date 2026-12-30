/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativePrimary
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MapReciprocity

/-! # Open subgroups of nonzero degree for relative tame reciprocity -/

@[expose] public section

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

/-- The open subgroup correspondence in the relative tame quotient. -/
def RelativeCorrespondence : Prop :=
  ∀ H : OpenAddSubgroup A, H.toAddSubgroup.map d₀ ≠ ⊥ → Corresponds ρ H.toAddSubgroup

omit [IsIntegral X] in
theorem relative_map_degree (H : AddSubgroup A) :
    (H.comap q).map (degree p) = H.map d₀ := by
  have he : degree p = (d₀).comp q := rfl
  rw [he, ← AddSubgroup.map_map, AddSubgroup.map_comap_eq_self_of_surjective
    (surjective_relativeQuotient p g)]

/-- A horizontal curve with open image gives an open subgroup in the
closure of the image of each open subgroup of nonzero degree. -/
theorem relative_open_closure (h : HasOpenRelativeCurve p z g (toRelative p g z))
    (H : OpenAddSubgroup A) (hh : H.toAddSubgroup.map d₀ ≠ ⊥) :
    IsOpen ((H.toAddSubgroup.map ρ).topologicalClosure : Set (Additive G)) := by
  obtain ⟨C, _, c, i, _, _, _, hi, _, L, _, _, a, ho⟩ := h
  have := SmoothOfRelativeDimension.isCurve c
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := locallyOfFiniteType_of_comp i p
  let u := mapClasses c p i hi
  let v := (toRelative p g z).comp (abelianFundamentalGroupHom a i z)
  let K := OpenAddSubgroup.comap q (continuous_relativeQuotient p g) H
  let f := QuotientAddGroup.mk' K.toAddSubgroup
  have ht := quotient_torsion p K.toAddSubgroup K.isOpen
    (show (H.toAddSubgroup.comap q).map (degree p) ≠ ⊥ by rwa [relative_map_degree])
  have hd : (H.toAddSubgroup.comap ((q).comp u)).map (degree c) ≠ ⊥ := by
    have he : H.toAddSubgroup.comap ((q).comp u) = (f.comp u).ker := by
      ext x
      exact (QuotientAddGroup.eq_zero_iff (N := K.toAddSubgroup) (u x)).symm
    rw [he]
    exact character_degree_ne_bot ht _
  have : T2Space (Additive G) := (inferInstance : T2Space G)
  let U := OpenAddSubgroup.comap u (continuous_mapClasses _ _ _ _) K
  exact isOpen_closure_map_of_open_range _ _ (reciprocity c a) ((q).comp u)
    v.toMonoidHom.toAdditive (dense_reciprocity c a) v.continuous ho
    (fun b => congrArg (fun x => Additive.ofMul (toRelative p g z x))
      (reciprocity_mapClasses c p i hi a z b).symm)
    (GeometricSequence.openCorrespondence c a (curve_geometricSequence c a) U hd)

theorem relative_correspondence_of_criterion (h : RelativeCriterion p z g (toRelative p g z) (𝟙 X))
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d] (hg : g ≫ d = p) :
    RelativeCorrespondence p g z := by
  intro H hh
  exact corresponds_of_primary ρ H.toAddSubgroup (dense_relativeReciprocity p g z) H.isOpen
    (relative_open_closure p g z (hasOpenRelativeCurve p g z h) H hh)
    (relative_primary_extension p g z h d hg)

/-- The open correspondence for any generically smooth map to a smooth
curve. Neither the morphism nor the base curve need be proper. -/
theorem relative_correspondence (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (hs : ∃ V : X.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g)) :
    RelativeCorrespondence p g z :=
  relative_correspondence_of_criterion p g z
    (relative_criterion p z g _ (verticalTarget_relative p g d hg z) d hg hs) d hg

end HigherDimensionalClassFieldTheory.Wiesend
