/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PointRule

/-! # The equivalence between consistent point subgroups and splitting tests -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

/-- Open normal subgroups at the points, written on all finite
extensions of their residue fields with the pullback condition. -/
structure PointAssignment (X : Scheme.{u}) where
  /-- The open subgroup of the fundamental group of the field. -/
  point : ∀ {F : Type u} [Field F] [Finite F], (Spec (.of F) ⟶ X) →
    OpenNormalSubgroup π₁ᵉᵗ(ξ₀ F)
  /-- Change of residue field is inverse image, for every path. -/
  extend : ∀ {F E : Type u} [Field F] [Finite F] [Field E] [Finite E]
    (x : Spec (.of E) ⟶ X) (b : Spec (.of F) ⟶ Spec (.of E))
    (s : fiber ((ξ₀ F) ≫ b) ≅ fiber (ξ₀ E)),
      coverSubgroup (point x) b (ξ₀ F) s = point (b ≫ x)

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

namespace PointAssignment

variable (P : PointAssignment X)

/-- Record complete splitting at each point. -/
def rule : SplittingRule X where
  splits {F} _ _ x := ∃ g : π₁ᵉᵗ(ξ₀ F), IsFieldFrobenius (ξ₀ F) (𝟙 _) g ∧ g ∈ P.point x

theorem splits_iff (x : Spec (.of E) ⟶ X)
    {g : π₁ᵉᵗ(ξ₀ E)} (hg : IsFieldFrobenius (ξ₀ E) (𝟙 _) g) :
    P.rule.splits x ↔ g ∈ P.point x := by
  constructor
  · rintro ⟨b, hb, h⟩
    exact (hb.mem_iff hg (P.point x)).mp h
  · exact fun h => ⟨_, hg, h⟩

theorem fits_of_compat [IsIntegral Y] (i : Y ⟶ X)
    {y : Spec (.of L) ⟶ Y} {N : OpenNormalSubgroup π₁ᵉᵗ(y)}
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y)
      (s : fiber ((ξ₀ F) ≫ x) ≅ fiber y), coverSubgroup N x (ξ₀ F) s = P.point (x ≫ i)) :
    (P.rule.pull i).Fits N := by
  intro F _ _ x g hg
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (ξ₀ F) (𝟙 _)
  let s := (nonempty_fiber_iso ((ξ₀ F) ≫ x) y).some
  rw [SplittingRule.pull_splits, P.splits_iff (x ≫ i) ha, ← h x s]
  have hx := (ha.map x).conjAut y s
  rw [Category.id_comp] at hx
  exact hg.mem_iff hx N

theorem fits_point (x : Spec (.of E) ⟶ X) : (P.rule.pull x).Fits (P.point x) :=
  P.fits_of_compat x (P.extend x)

theorem hasPoints : P.rule.HasPoints :=
  fun x => ⟨_, P.fits_point x⟩

@[simp]
theorem atPoint_rule (x : Spec (.of E) ⟶ X) :
    SplittingRule.HasPoints.atPoint P.hasPoints x = P.point x :=
  SplittingRule.Fits.unique (SplittingRule.HasPoints.fits P.hasPoints x)
    (dense_fieldFrobeniusElements_smooth (𝟙 _) (ξ₀ E)) (P.fits_point x)

@[ext]
theorem ext {P Q : PointAssignment X}
    (h : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), P.point x = Q.point x) :
    P = Q := by
  cases P
  cases Q
  congr
  funext F i j x
  exact h x

end PointAssignment

namespace SplittingRule

variable {D : SplittingRule X}

/-- Reconstruction on every finite field, with the full subgroups. -/
def HasPoints.assignment (h : D.HasPoints) : PointAssignment X where
  point x := h.atPoint x
  extend x b s := h.compat x (h.fits x) b s

@[simp]
theorem HasPoints.rule_assignment (h : D.HasPoints) : h.assignment.rule = D := by
  suffices ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
      h.assignment.rule.splits x = D.splits x by
    change SplittingRule.mk (@h.assignment.rule.splits) = SplittingRule.mk (@D.splits)
    apply congrArg SplittingRule.mk
    funext F i j x
    exact this x
  intro F _ _ x
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (ξ₀ F) (𝟙 _)
  exact propext ((h.assignment.splits_iff x ha).trans (h.splits_iff x ha).symm)

end SplittingRule

/-- No information on point subgroups is lost by recording all splitting tests. -/
def pointAssignmentEquiv : PointAssignment X ≃ {D : SplittingRule X // D.HasPoints} where
  toFun P := ⟨P.rule, P.hasPoints⟩
  invFun D := SplittingRule.HasPoints.assignment D.property
  left_inv P := PointAssignment.ext (fun x => P.atPoint_rule x)
  right_inv D := Subtype.ext (SplittingRule.HasPoints.rule_assignment D.property)

end AlgebraicGeometry.FiniteEtale
