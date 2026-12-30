/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Index
public import Nyll.EtaleFundamentalGroups.CoveringData.BoundedExtension
public import Nyll.EtaleFundamentalGroups.Inertia.SingleInertia
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceGaloisNaturality

/-! # Bounding inertia in a possibly noncommutative quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale
open TopologicalSpace EtaleFundamentalGroups.Inertia

namespace SplittingRule

attribute [local instance] isDominant_fromSpecStalk_genericPoint
  Scheme.Hom.isDominant_of_isOpenImmersion

variable {X Y C T : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral C] [IsIntegral T]
    {D : SplittingRule X} {j : X ⟶ C} [IsOpenImmersion j] {B n : ℕ}

local notation "F" => X.functionField
local notation "L" => Y.functionField
local notation "Ω" => SeparableClosure F
local notation "Λ" => SeparableClosure L
local notation "pX" => X.fromSpecStalk (genericPoint X)
local notation "pY" => Y.fromSpecStalk (genericPoint Y)
local notation "ηX" => (ξ F Ω ≫ pX)
local notation "ηY" => (ξ L Λ ≫ pY)

/-- An order bound on the cover of the open and an exponent bound on
the images of the individual inertia groups on the completion. -/
def InertiaBound (D : SplittingRule X) (j : X ⟶ C) [IsOpenImmersion j] (B n : ℕ) : Prop :=
  ∃ N : OpenNormalSubgroup π₁ᵉᵗ(ηX), D.Fits N ∧ N.toSubgroup.index ≤ B ∧
    ∀ (x : closedPoints C) (σ : Gal(Ω/F)), IsInertiaAt (pX ≫ j) x.val σ →
      fieldSourceAbsoluteGaloisHom F Ω pX σ ^ n ∈ N

/-- If the individual inertia groups act trivially then the same order
bound works for an extension to the smooth completion. -/
theorem InertiaBound.extendsOver [IsNormalIntegral X] {k : Type u} [Field k]
    (h : D.InertiaBound j B 1)
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] :
    D.ExtendsOver j B := by
  obtain ⟨N, hN, hB, hn⟩ := h
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have := Smooth.isNormalIntegral_of_isIntegral c
  let v := fieldSourceAbsoluteGaloisHom F Ω pX
  have hk : (fieldSourceAbsoluteGaloisHom F Ω (pX ≫ j)).toMonoidHom.ker ≤
      N.toSubgroup.comap v.toMonoidHom := by
    apply (fieldSourceAbsoluteGaloisHom_ker_le_iff (pX ≫ j) Ω c _
      (N.toOpenSubgroup.isClosed.preimage v.continuous)).mpr
    intro x
    refine (sourceInertia_le_iff _ _ _).mpr fun σ hσ => ?_
    have he := hn x σ hσ
    rw [pow_one] at he
    exact he
  have := LocallyOfFiniteType.isLocallyNoetherian c
  apply hN.extendsOver j hB
  have : QuasiCompact pX := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  intro g hg
  obtain ⟨σ, rfl⟩ := fieldSourceAbsoluteGaloisHom_surjective F Ω pX g
  apply hk
  have he := fieldSourceAbsoluteGaloisHom_naturality F F Ω j pX (pX ≫ j)
    (Category.assoc _ _ _) σ
  change fundamentalGroupHom j ηX (fieldSourceAbsoluteGaloisHom F Ω pX σ) = 1 at hg
  rw [hg, map_one] at he
  exact he.symm

end SplittingRule

end AlgebraicGeometry.FiniteEtale
