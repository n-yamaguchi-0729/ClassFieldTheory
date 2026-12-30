/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.ClosedPointRayInertia
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # The unramified quotient and the abelianized fundamental group of a proper curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve ProCGroups
open LocalClassFieldTheory FunctionField.RayClass

namespace EtaleFundamentalGroups.Inertia

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

local notation "F" => X.functionField
local notation "Ω" => SeparableClosure F
local notation "η" => X.genericExtensionMorphism Ω
local notation "q" => X.fromSpecStalk (genericPoint X)

private theorem smoothCurve_generic_surjective [IsNormalIntegral X] :
    Function.Surjective (fieldSourceAbsoluteGaloisHom F Ω q) := by
  have : IsDominant q := isDominant_fromSpecStalk_genericPoint X
  have : QuasiCompact q :=
    { isCompact_preimage := fun V _ _ ↦ (Set.toFinite (q ⁻¹' V)).isCompact }
  exact fieldSourceAbsoluteGaloisHom_surjective F Ω q

/-- For a normal integral scheme the geometric generic point gives a
surjection on topological abelianizations. -/
theorem genericAbelian_surjective [IsNormalIntegral X] :
    Function.Surjective (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω q)) :=
  TopologicalAbelianization.surjective_map_of_surjective _
    (smoothCurve_generic_surjective (X := X))

/-- For a smooth proper integral curve the kernel on abelianizations is exactly
the Artin image of the everywhere integral units. -/
theorem genericAbelian_ker :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom F Ω q)).toMonoidHom.ker =
      artinRaySubgroup (0 : AlgebraicCurve.Modulus k F) := by
  intro base alg tower curve principal
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral c
  rw [TopologicalAbelianization.ker_map_of_surjective (fieldSourceAbsoluteGaloisHom F Ω q)
    (smoothCurve_generic_surjective (X := X)),
    canonicalFieldSourceAbsoluteGaloisHom_ker_localUnits c,
    artinRaySubgroup_eq_topologicalClosure_iSup]
  exact congrArg Subgroup.topologicalClosure
    ((closedPointPlace_surjective c).iSup_comp (fun v ↦ placeArtinUnitImage v 0))

/-- The generic point identifies the unramified abelian Galois quotient with
the full topological abelianization of the curve's étale fundamental group. -/
def unramifiedEquivAbelian :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F],
    (localAbsoluteAbelianProfinite F ⧸ artinRaySubgroup (0 : AlgebraicCurve.Modulus k F)) ≃ₜ*
      TopologicalAbelianization π₁ᵉᵗ(η) := by
  intro base alg tower curve principal
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsNormalIntegral X := Smooth.isNormalIntegral_of_isIntegral c
  let H := artinRaySubgroup (0 : AlgebraicCurve.Modulus k F)
  let g := fieldSourceAbsoluteGaloisHom F Ω q
  let f : localAbsoluteAbelianProfinite F →ₜ*
      TopologicalAbelianization π₁ᵉᵗ(η) :=
    TopologicalAbelianization.map g
  have h : f.toMonoidHom.ker = H := genericAbelian_ker c
  let lift := QuotientGroup.liftₜ H f h.symm.le
  refine ContinuousMulEquiv.ofBijectiveCompactToT2 lift.toMonoidHom
    lift.continuous_toFun ⟨?_, ?_⟩
  · exact (QuotientGroup.injective_lift_iff H f.toMonoidHom h.symm.le).mpr h.symm
  · intro y
    obtain ⟨a, ha⟩ := genericAbelian_surjective (X := X) y
    exact ⟨QuotientGroup.mk' H a, ha⟩

/-- A Galois representative is carried to its actual action on the generic fibre. -/
theorem unramifiedEquivAbelian_mk :
    let _ : Algebra k F := (baseToFunctionField c).toAlgebra
    ∀ [Algebra (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F]
      [FunctionField k F] [HasPrincipalDivisors k F]
      (σ : Gal(Ω/F)),
    unramifiedEquivAbelian c (QuotientGroup.mk' (artinRaySubgroup (0 : AlgebraicCurve.Modulus k F))
      (localAbsoluteAbelianizationQuotientMap F σ)) =
      TopologicalAbelianization.mk _ (fieldSourceAbsoluteGaloisHom F Ω q σ) := by
  intro base alg tower curve principal σ
  rfl

end EtaleFundamentalGroups.Inertia
