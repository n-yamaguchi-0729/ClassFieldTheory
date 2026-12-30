/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.InertTest
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint

/-! # A single test cover for surjectivity on a finite quotient -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (δ : π₁ᵉᵗ(z) →ₜ* G)

/-- The pointed cover associated to the kernel tests surjectivity
for every choice of geometric point and transport. -/
theorem exists_galois_quotient_test (hs : Function.Surjective δ) :
    ∃ W : FiniteEtale X, IsGalois W ∧
      ∀ {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X), IsConnected ((pullback i).obj W) →
        ∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C)
          (s : fiber (w ≫ i) ≅ fiber z), Function.Surjective (pullbackQuotient δ i w s) := by
  obtain ⟨W, hW, b, hb⟩ := exists_galois_object_point_stabilizer_eq_any_universe
    (fiber z) (ProCGroups.ProC.OpenNormalSubgroup.ker δ)
  refine ⟨W, hW, ?_⟩
  intro C _ i hi L _ _ w s a
  obtain ⟨g, rfl⟩ := hs a
  let J := (pullback i).obj W
  let e := (pullbackFiberIso i w).app W
  let t : (fiber w).obj J ≅ (fiber z).obj W := e ≪≫ s.app W
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso t.hom).surjective b
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso t.hom).surjective (g • b)
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(w) x y
  let d := s.conjAut (fundamentalGroupHom i w c)
  have he : e.hom (c • x) = fundamentalGroupHom i w c • e.hom x :=
    pullbackFiberIso_hom_fundamentalGroupHom_apply i w c W x
  have hd : d • b = g • b := by
    calc
      _ = d • t.hom x := congrArg (d • ·) hx.symm
      _ = t.hom (c • x) := (conjAut_smul_fiber s _ (e.hom x)).trans
        (congrArg (s.hom.app W) he.symm)
      _ = _ := by rw [hc, hy]
  have hm : d⁻¹ * g ∈ MulAction.stabilizer π₁ᵉᵗ(z) b := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, hd]
  rw [hb] at hm
  change δ (d⁻¹ * g) = 1 at hm
  rw [map_mul, map_inv, inv_mul_eq_one] at hm
  exact ⟨c, hm⟩

end AlgebraicGeometry.FiniteEtale
