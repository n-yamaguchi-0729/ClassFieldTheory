/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CharacterCriterion
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianOpenImage

/-! # Open images of arithmetic class groups under reciprocity -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

private theorem open_image_map {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [CompactSpace A]
    [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B] [T2Space B]
    (v : A →+ B) (hc : Continuous v) (ho : IsOpen (Set.range v)) (V : OpenAddSubgroup A) :
    IsOpen (V.toAddSubgroup.map v : Set B) := by
  have hi : (V.toAddSubgroup.map v).FiniteIndex := by
    constructor
    rw [AddSubgroup.index_map]
    have := AddSubgroup.quotient_finite_of_isOpen v.range ho
    have := AddSubgroup.quotient_finite_of_isOpen (V.toAddSubgroup ⊔ v.ker)
      (AddSubgroup.isOpen_mono le_sup_left V.isOpen)
    exact mul_ne_zero AddSubgroup.index_ne_zero_of_finite AddSubgroup.index_ne_zero_of_finite
  exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex _ ((V.isClosed.isCompact.image hc).isClosed)

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

local notation "A" x:max => Additive (TopologicalAbelianization π₁ᵉᵗ(x))

/-- An open image can be tested after any morphism whose image in the
abelian fundamental group is open, in particular after a section of a
family with finite abelian kernel. -/
theorem OpenImage.of_map (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (i : Y ⟶ X) [LocallyOfFiniteType i]
    (ho : IsOpen (Set.range (abelianFundamentalGroupHom y i z))) (h : OpenImage q y) :
    OpenImage p z := by
  let u := mapClasses q p i
  have hu : Continuous u := continuous_mapClasses _ _ _
  let v : A y →+ A z := (abelianFundamentalGroupHom y i z).toMonoidHom.toAdditive
  have hc : Continuous v := (abelianFundamentalGroupHom y i z).continuous
  have : CompactSpace (A y) := inferInstanceAs (CompactSpace (TopologicalAbelianization π₁ᵉᵗ(y)))
  have : CompactSpace (A z) := inferInstanceAs (CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  have : T2Space (A z) := inferInstanceAs (T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  intro H
  let U : OpenAddSubgroup (Classes q) := ⟨H.toAddSubgroup.comap u, H.isOpen.preimage hu⟩
  let V : OpenAddSubgroup (A y) := ⟨U.toAddSubgroup.map (reciprocity q y), h U⟩
  apply AddSubgroup.isOpen_mono _ (open_image_map v hc ho V)
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨u a, ha, (congrArg Additive.ofMul (reciprocity_mapClasses q p i y z a)).symm⟩

theorem OpenImage.of_etale [IsNormal X] (i : Y ⟶ X) [Etale i] [QuasiCompact i]
    [IsSeparated (i ≫ p)] (h : OpenImage (i ≫ p) y) : OpenImage p z := by
  have := p.arithmetic_locallyNoetherian
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  exact OpenImage.of_map p z y (i ≫ p) i (isOpen_abelian_range_etale y z i) h

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
