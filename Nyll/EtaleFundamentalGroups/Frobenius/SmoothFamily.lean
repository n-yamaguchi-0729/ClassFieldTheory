/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FibreOrbit
public import Nyll.EtaleFundamentalGroups.Frobenius.FibreComparison
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected

/-! # Frobenius actions in a family with geometrically integral fibres -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {W Y S : Scheme.{u}} {Ω L : Type u} [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L]

omit [IsSepClosed L] in
/-- Matching two actions on a pullback at one point matches them on the original
cover at its image. -/
theorem map_fibre_smul_eq (i : S ⟶ Y) (y : Spec (.of L) ⟶ S) (A : FiniteEtale Y)
    {a g : π₁ᵉᵗ(y)} {v : (fiber y).obj ((pullback i).obj A)} (h : a • v = g • v) :
    fundamentalGroupHom i y a • (pullbackFiberIso i y).hom.app A v =
      fundamentalGroupHom i y g • (pullbackFiberIso i y).hom.app A v := by
  exact (pullbackFiberIso_hom_fundamentalGroupHom_apply i y a A v).symm.trans
    ((congrArg ((pullbackFiberIso i y).hom.app A) h).trans
      (pullbackFiberIso_hom_fundamentalGroupHom_apply i y g A v))

/-- At a point of a fibre, the action of an element of the total fundamental
group can be reproduced using the fundamental group of the fibre, provided
its action on the base cover is already a Frobenius action. -/
theorem exists_fibre_action [IsIntegral W] [IsIntegral Y]
    {r : Y ⟶ W} [UniversallyOpen r] [GeometricallyIntegral r]
    {A : FiniteEtale Y} {B : FiniteEtale W}
    (d : A.left ⟶ B.left) [GeometricallyIntegral d] (hc : A.hom ≫ r = d ≫ B.hom)
    (z : Spec (.of Ω) ⟶ Y) (g : π₁ᵉᵗ(z))
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ W)
    {a : π₁ᵉᵗ(z ≫ r)} (ha : IsFieldFrobenius (z ≫ r) x a)
    (hg : ∀ v : (fiber (z ≫ r)).obj B, a • v = fundamentalGroupHom r z g • v)
    {i : S ⟶ Y} {q : S ⟶ Spec (.of E)} [UniversallyOpen q] [GeometricallyIntegral q]
    (h : IsPullback i q r x) (y : Spec (.of L) ⟶ S) (v : (fiber (y ≫ i)).obj A) :
    ∃ (s : fiber z ≅ fiber (y ≫ i)) (b : π₁ᵉᵗ(y)),
      fundamentalGroupHom i y b • v = s.conjAut g • v := by
  have := geometricallyConnected_of_geometricallyIrreducible r
  obtain ⟨b, hb⟩ := exists_fibre_element_over_frobenius r x i q h.w y
  obtain ⟨s, hs⟩ := exists_path_matching_base_action r z (y ≫ i)
    (fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected r _)
    B g (fundamentalGroupHom i y b) x ha hg hb
  let k := (fundamentalGroupHom i y b)⁻¹ * s.conjAut g
  have hk (u : (fiber ((y ≫ i) ≫ r)).obj B) : fundamentalGroupHom r (y ≫ i) k • u = u := by
    dsimp only [k]
    rw [map_mul, map_inv, mul_smul, hs, inv_smul_smul]
  obtain ⟨l, hl⟩ := exists_smul_of_fibre_eq d hc h y v (k • v)
    (lift_comp_eq_of_fixed d hc _ k hk v)
  refine ⟨s, b * l, ?_⟩
  rw [map_mul, mul_smul, hl]
  dsimp only [k]
  rw [mul_smul, smul_inv_smul]

/-- Density on the base and on its fibres gives a Frobenius action at a lift in
any connected cover admitting a geometrically integral map to a base cover. -/
theorem exists_fieldFrobenius_action_of_fibres [IsIntegral W] [IsIntegral Y]
    (r : Y ⟶ W) [UniversallyOpen r] [GeometricallyIntegral r]
    (z : Spec (.of Ω) ⟶ Y)
    (hw : Dense (fieldFrobeniusElements (z ≫ r)))
    (hf : ∀ (E : Type u) [Field E] [Finite E] (x : Spec (.of E) ⟶ W)
      [IsIntegral (Limits.pullback r x)] (L : Type u) [Field L] [IsSepClosed L]
      (y : Spec (.of L) ⟶ Limits.pullback r x), Dense (fieldFrobeniusElements y))
    (A : FiniteEtale Y) [ConnectedSpace A.left] (B : FiniteEtale W)
    (d : A.left ⟶ B.left) [GeometricallyIntegral d] (hc : A.hom ≫ r = d ≫ B.hom)
    (g : π₁ᵉᵗ(z)) :
    ∃ a ∈ fieldFrobeniusElements z, ∃ v : (fiber z).obj A, a • v = g • v := by
  obtain ⟨a, ⟨E, _, _, x, ha⟩, hg⟩ :=
    exists_fieldFrobenius_action_of_dense hw B (fundamentalGroupHom r z g)
  let S := Limits.pullback r x
  let i := Limits.pullback.fst r x
  let q := Limits.pullback.snd r x
  have : IsIntegral S := GeometricallyIntegral.isIntegral_of_subsingleton q
  let y := S.algClosedPointHom (Classical.arbitrary S)
  have := isConnected_of_connectedSpace_left A
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber (y ≫ i)) A
  obtain ⟨s, b, hb⟩ := exists_fibre_action d hc z g x ha hg
    (IsPullback.of_hasPullback r x) y v
  obtain ⟨c, ⟨F, _, _, u, hu⟩, h⟩ := exists_fieldFrobenius_action_of_dense
    (hf E x _ y) ((pullback i).obj A) b
  have he : fundamentalGroupHom i y c • v = s.conjAut g • v := by
    have ht := map_fibre_smul_eq i y A (h ((pullbackFiberIso i y).inv.app A v))
    have hv : (pullbackFiberIso i y).hom.app A ((pullbackFiberIso i y).inv.app A v) = v :=
      FintypeCat.inv_hom_id_apply ((pullbackFiberIso i y).app A) v
    rw [hv] at ht
    exact ht.trans hb
  refine ⟨_, ((hu.map i).conjAut z s.symm).mem, s.inv.app A v, ?_⟩
  have hs : s.symm.conjAut (s.conjAut g) = g := s.conjAut.symm_apply_apply g
  exact (conjAut_smul_fiber s.symm _ v).trans ((congrArg (s.inv.app A) he).trans
    ((conjAut_smul_fiber s.symm _ v).symm.trans (congrArg (· • s.inv.app A v) hs)))

end AlgebraicGeometry.FiniteEtale
