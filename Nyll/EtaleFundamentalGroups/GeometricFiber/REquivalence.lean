/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProjectiveLine
public import Nyll.SchemeTheory.ProjectiveSpace.REquivalence
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBijective
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGenericPoint

/-! # R-equivalence and abelianized fundamental groups -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace ProCGroups.Abelian
open AlgebraicGeometry.FiniteEtale

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

variable {X Y : Scheme.{u}} [IsIntegral X] {Ω L : Type u} [Field Ω] [Field L]
    [IsSepClosed Ω] [IsSepClosed L] (z : Spec (.of Ω) ⟶ X)
    {f : X ⟶ Y} {E : Type u} [Field E] {x y : Spec (.of E) ⟶ X}

local notation "πab" => abelianFundamentalGroupHom

/-- R-equivalent points induce identical maps on the abelianized étale
fundamental group, even for imperfect parameter fields. -/
theorem REquivalent.abelianFundamentalGroupHom_eq (a : Spec (.of L) ⟶ Spec (.of E))
    (h : REquivalent f x y) : πab a x z = πab a y z := by
  induction h with
  | refl => rfl
  | line m t hm u v hu hv =>
    have e := fundamentalGroupHom_bijective_projectiveLine E (a ≫ u)
    exact abelianFundamentalGroupHom_eq_of_sections a z (a ≫ u) (ProjSpace.π E 1)
      (abelianFundamentalGroupHom_bijective_of_bijective _ _ a e).1 u v hu hv m
  | trans _ _ s t => exact s.trans t

/-- A split morphism with universally R-trivial fibres on a normal integral
source induces a bijection on abelianized étale fundamental groups. Only
the generic point needs to be compared with its image on the section. -/
theorem HasRTrivialFibers.abelianFundamentalGroupHom_bijective
    [IsNormalIntegral X] [ConnectedSpace Y] (w : Spec (.of L) ⟶ Y)
    (h : HasRTrivialFibers f) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Function.Bijective (πab z f w) := by
  let j := X.fromSpecStalk (genericPoint X)
  have : QuasiCompact j :=
    { isCompact_preimage := fun U _ _ ↦ (Set.toFinite (j ⁻¹' U)).isCompact }
  have : IsDominant j := isDominant_fromSpecStalk_genericPoint X
  let a := Spec.map (CommRingCat.ofHom
    (algebraMap X.functionField (AlgebraicClosure X.functionField)))
  have he : REquivalent f j (j ≫ f ≫ s) := h X.functionField j _
    (by rw [Category.assoc, Category.assoc, hs, Category.comp_id])
  exact abelianFundamentalGroupHom_bijective_of_generic a z w j f s hs
    (he.abelianFundamentalGroupHom_eq z a)

end AlgebraicGeometry
