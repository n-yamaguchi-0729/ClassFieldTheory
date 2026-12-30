/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization
public import Nyll.EtaleFundamentalGroups.Frobenius.Powers
public import Nyll.GaloisCohomology.Topology.FrobeniusGenerator
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Triviality of Frobenius on a section or in a covering quotient -/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X T : Scheme.{u}} [IsIntegral X] [IsIntegral T] {k : Type u} [Field k] [Finite k]

/-- A continuous character annihilating the Frobenius of a field-valued
point is trivial on the entire group of the field. -/
theorem comp_eq_one_of_fieldFrobenius
    (r : Spec (.of k) ⟶ T) (L : Type u) [Field L] [Algebra k L]
    [IsSepClosure k L] [IsSepClosed L]
    {A : Type*} [Group A] [TopologicalSpace A] [T1Space A]
    (χ : π₁ᵉᵗ(ξ k L ≫ r) →ₜ* A)
    (h : ∀ g, IsFieldFrobenius (ξ k L ≫ r) r g → χ g = 1) :
    χ.comp (fundamentalGroupHom r (ξ k L)) = 1 := by
  let := Fintype.ofFinite k
  let F := fieldSourceAbsoluteGaloisHom k L r
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hσ : IsFieldFrobenius (ξ k L ≫ r) r (F σ) := by
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, Iso.refl _, ?_⟩
    apply Aut.ext
    change ((Iso.refl (fiber (ξ k L ≫ r))).conjAut (F σ)).asIso = (F σ).asIso
    rw [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  have hs : Subgroup.zpowers σ ≤ (χ.comp F).toMonoidHom.ker :=
    Subgroup.zpowers_le.mpr (show χ (F σ) = 1 from h _ hσ)
  apply ContinuousMonoidHom.ext
  intro g
  obtain ⟨a, rfl⟩ := (suppliedGaloisEquivFundamentalGroup k L).surjective g
  exact Subgroup.topologicalClosure_minimal _ hs (ProCGroups.ContinuousMonoidHom.isClosed_ker _)
    (GaloisCohomology.dense_frobenius_zpowers k L a)

/-- If the Frobenius of a point of the target vanishes in the quotient
of a Galois cover, the corresponding source Frobenius fixes a point of
the pullback. The two geometric base points may be independent. -/
theorem exists_fixed_of_fieldFrobenius_quotient_eq_one
    {Λ Ω : Type u} [Field Λ] [Field Ω] [IsSepClosed Λ] [IsSepClosed Ω]
    (b : Spec (.of Λ) ⟶ X) (V : FiniteEtale X) [IsGalois V] (v : (fiber b).obj V)
    (i : T ⟶ X) (z : Spec (.of Ω) ⟶ T) (x : Spec (.of k) ⟶ T)
    (g : π₁ᵉᵗ(b)) (hg : IsFieldFrobenius b (x ≫ i) g)
    (hδ : ProCGroups.ProC.OpenNormalSubgroup.quotientProj (galoisPointStabilizer V b v) g = 1)
    (a : π₁ᵉᵗ(z)) (ha : IsFieldFrobenius z x a) :
    ∃ u : (fiber z).obj ((pullback i).obj V), a • u = u := by
  let t := (nonempty_fiber_iso (z ≫ i) b).some
  obtain ⟨c, hc⟩ := hg.conjugate ((ha.map i).conjAut b t)
  have hfix : fundamentalGroupHom i z a • (t.app V).inv v = (t.app V).inv v := by
    change fundamentalGroupHom i z a ∈ MulAction.stabilizer π₁ᵉᵗ(z ≫ i) ((t.app V).inv v)
    rw [stabilizer_of_fiberIso_inv V _ _ t v]
    change t.conjAut (fundamentalGroupHom i z a) ∈ galoisPointStabilizer V b v
    apply ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mp
    rw [hc, map_mul, map_mul, hδ, mul_one, map_inv, mul_inv_cancel]
  let e := (pullbackFiberIso i z).hom.app V
  obtain ⟨u, hu⟩ : ∃ u : (fiber z).obj ((pullback i).obj V), e u = (t.app V).inv v :=
    (ConcreteCategory.bijective_of_isIso e).surjective _
  refine ⟨u, (ConcreteCategory.bijective_of_isIso e).injective ?_⟩
  refine (pullbackFiberIso_hom_fundamentalGroupHom_apply i z a V u).trans ?_
  change fundamentalGroupHom i z a • e u = e u
  rwa [hu]

end AlgebraicGeometry.FiniteEtale
