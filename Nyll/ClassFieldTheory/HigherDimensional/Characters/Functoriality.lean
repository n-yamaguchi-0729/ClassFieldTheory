/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Extension
public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Functoriality

/-! # Functoriality of unramified characters over different base fields -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "T" => AddCircle (1 : ℚ)

variable {L Λ : Type u} [Field L] [Finite L] [Field Λ] [IsSepClosed Λ]
    {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of L)) [IsProper q]
    (y : Spec (.of Λ) ⟶ Y) (f : Y ⟶ X) [IsProper f]

/-- Functoriality for proper maps without a common ground field. -/
theorem reciprocity_intrinsicPush (a : ChowZero q) :
    abelianFundamentalGroupHom y f z (reciprocity q y a).toMul =
      (reciprocity p z (ChowZero.intrinsicPush q p f a)).toMul := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨b, rfl⟩ := ChowZero.classOf_surjective q a
  rw [ChowZero.intrinsicPush_classOf, reciprocity_classOf, reciprocity_classOf,
    artin_push q y p z f]

namespace IsClassFieldTheory

variable {q y} (h : IsClassFieldTheory q y) (χ : ChowZero p →+ T)

omit [Finite k] [IsIntegral X] in
/-- The character corresponding to the pullback of a Chow character takes
the residue-degree multiple of the original value at the image point. -/
theorem character_intrinsicPush_frobenius (x : closedPoints Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    let := q.finite_residueField_of_closed x
    h.character (χ.comp (ChowZero.intrinsicPush q p f))
      (Additive.ofMul (closedPointFrobenius y x)) =
      f.residueDegree x.val • χ (ChowZero.classOf p (ZeroCycle.point (f.onClosedPoints x))) := by
  intro jac fin
  rw [← reciprocity_point q y x, character_reciprocity, AddMonoidHom.comp_apply,
    ChowZero.intrinsicPush_classOf, ZeroCycle.push_point, map_nsmul, map_nsmul]

variable {p z}

/-- The continuous characters attached to the two Chow groups are compatible
with the natural map of abelianized fundamental groups. -/
theorem character_intrinsicPush (H : IsClassFieldTheory p z) :
    h.character (χ.comp (ChowZero.intrinsicPush q p f)) =
      (H.character χ).comp (abelianFundamentalGroupHom y f z).toMonoidHom.toAdditive := by
  symm
  apply h.character_ext
  · let : TopologicalSpace T := ⊥
    have hc : Continuous (abelianFundamentalGroupHom y f z).toMonoidHom.toAdditive :=
      (abelianFundamentalGroupHom y f z).continuous
    exact (H.continuous_character χ).comp hc
  · intro x fin
    rw [← reciprocity_point q y x, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    change H.character χ
      (Additive.ofMul (abelianFundamentalGroupHom y f z (reciprocity q y _).toMul)) = _
    rw [reciprocity_intrinsicPush p z q y f]
    exact H.character_reciprocity χ (ChowZero.intrinsicPush q p f
      (ChowZero.classOf q (ZeroCycle.point x)))

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
