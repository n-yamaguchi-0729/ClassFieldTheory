/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceSupported
public import Nyll.SchemeTheory.Nisnevich.OpenRestriction
public import Nyll.SchemeTheory.Nisnevich.PointCoefficients

/-! # Locality of point cohomology in the coefficient sheaf

In all degrees, a map of coefficients invertible near a point gives
an isomorphism on the colimit over its Zariski neighbourhoods. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (V : X.Opens) (t : F ⟶ G) [IsIso ((openRestriction V).map t)]

theorem closureMap_bijective_of_isIso_restrict (x : X) {U : X.Opens} (h : U ≤ V) (n : ℕ) :
    Function.Bijective (closureMap t x U n) :=
  supported_bijective_of_isIso_restrict (testObj V) t
    (testMap (inf_le_left : U ⊓ awayPoint x ≤ U)) (testMap h) n

theorem pointMap_bijective_of_isIso_restrict {x : X} (hv : x ∈ V) (n : ℕ) :
    Function.Bijective (pointMap t x n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨U, hu, b, rfl⟩ := exists_pointClass a
    rw [pointMap_class, pointClass_eq_zero_iff] at ha
    obtain ⟨W, hw, i, he⟩ := ha
    have j : W ⊓ V ≤ W := inf_le_left
    refine (pointClass_eq_zero_iff hu b).mpr ⟨W ⊓ V, ⟨hw, hv⟩, j.trans i, ?_⟩
    apply (closureMap_bijective_of_isIso_restrict V t x inf_le_right n).injective
    rw [map_zero, closureMap_res, ← closureRes_comp j i, he, map_zero]
  · intro a
    obtain ⟨U, hu, b, rfl⟩ := exists_pointClass a
    have j : U ⊓ V ≤ U := inf_le_left
    have hw : x ∈ U ⊓ V := ⟨hu, hv⟩
    obtain ⟨c, hc⟩ := (closureMap_bijective_of_isIso_restrict V t x inf_le_right n).surjective
      (closureRes G x j n b)
    refine ⟨pointClass F x hw n c, ?_⟩
    rw [pointMap_class, hc, pointClass_res]

end AlgebraicGeometry.Scheme.Nisnevich
