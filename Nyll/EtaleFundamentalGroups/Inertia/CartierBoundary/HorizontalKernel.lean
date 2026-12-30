/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianFibreKernel
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianInertia
import Nyll.ProCGroups.Abelian.FiniteImageBound
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Finiteness of the abelian kernel for horizontal boundary -/

public section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.CartierBoundary
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)

open ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

include p in
private theorem finite_strictImage
    [ConnectedSpace D.val.supportComplement] (E : Component D)
    [CharZero (X.residueField (componentPoint D E))]
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [TotallyDisconnectedSpace B]
    {Ξ : Type u} [Field Ξ] [IsSepClosed Ξ]
    (xi : Spec (.of Ξ) ⟶ Spec (.of (boundaryStrictFractionField D E)))
    (a : π₁ᵉᵗ(xi ≫ boundaryStrictGenericMorphism D hreg E) →ₜ* B) :
    Finite (a.comp (fundamentalGroupHom
      (boundaryStrictGenericMorphism D hreg E) xi)).toMonoidHom.range := by
  obtain ⟨N, hN⟩ := exists_strictInertia_card_bound.{u,v} p D hreg E xi
  apply finite_of_card_map_le _ N
  intro V
  rw [← MonoidHom.range_comp]
  exact hN _ ((quotientProj V).comp a)

variable [ConnectedSpace X] [CompactSpace X]

include p hreg in
/-- Removing a horizontal Cartier divisor from a connected arithmetic
scheme regular along the divisor adds at most a finite kernel on
abelianized fundamental groups. The divisor need not be smooth or split. -/
theorem finite_abelianKernel_of_horizontal
    (hh : ∀ E : Component D, CharZero (X.residueField (componentPoint D E)))
    {Ω Λ : Type u} [Field Ω] [Field Λ] [IsSepClosed Ω] [IsSepClosed Λ]
    (z : Spec (.of Ω) ⟶ D.val.supportComplement) (y : Spec (.of Λ) ⟶ X) :
    Finite (abelianFundamentalGroupHom z D.val.supportComplement.ι y).toMonoidHom.ker := by
  obtain ⟨hU, hker⟩ := fundamentalGroupHom_surjective_ker_eq_strictInertiaClosure D hreg
  have : ConnectedSpace D.val.supportComplement := hU
  obtain ⟨hs, he⟩ := hker Ω z
  obtain ⟨t⟩ := exists_boundaryStrictFiberPaths D hreg z
  have : IsNoetherian D.val.subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian D.val.subschemeι
    have := QuasiCompact.compactSpace_of_compactSpace D.val.subschemeι
    exact ⟨⟩
  have : Finite (Component D) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (α := D.val.subscheme)).to_subtype
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  let a := TopologicalAbelianization.mkₜ π₁ᵉᵗ(z)
  let H (E : Component D) : Subgroup (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    let : Field (boundaryStrictFractionField D E) := boundaryStrictFractionFieldField D hreg E
    ((a.comp (ContinuousMonoidHom.ofClass (continuousConjAut (t E)))).comp
      (fundamentalGroupHom (boundaryStrictGenericMorphism D hreg E)
        (boundaryStrictGenericPoint D hreg E))).toMonoidHom.range
  have hf : Finite ↥(⨆ E, H E) := by
    apply finite_iSup_of_finite
    intro E
    let : Field (boundaryStrictFractionField D E) := boundaryStrictFractionFieldField D hreg E
    have := hh E
    exact finite_strictImage p D hreg E (boundaryStrictGenericPoint D hreg E)
      (a.comp (ContinuousMonoidHom.ofClass (continuousConjAut (t E))))
  rw [abelianFundamentalGroupHom_ker_of_surjective _ _ _ hs, he,
    boundaryStrictInertiaClosure_eq_of_paths D hreg z t]
  apply Set.Finite.to_subtype
  apply (Set.finite_coe_iff.mp hf).subset
  apply Subgroup.map_le_iff_le_comap.mpr
  apply Subgroup.topologicalClosure_minimal _ _
    ((Set.finite_coe_iff.mp hf).isClosed.preimage a.continuous)
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨E, g, rfl⟩
  exact (le_iSup H E) (show _ ∈ H E from ⟨g, rfl⟩)

end EtaleFundamentalGroups.CartierBoundary
