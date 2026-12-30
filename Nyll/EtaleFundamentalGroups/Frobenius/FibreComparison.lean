/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Powers
public import Nyll.EtaleFundamentalGroups.Frobenius.Density
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceBasePointComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HomotopySequenceMaps
public import StacksFrontier.AlgebraicGeometry.Variety.GeometricIrreducibleComponents.ConnectedComponents

/-! # Comparing a prescribed action with Frobenius on the base of a family -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {W Y S : Scheme.{u}} [IsIntegral W]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {E : Type u} [Field E] [Finite E]

/-- Lift a Frobenius of the ground field of a fibre and compute its action on the
base. No rational point of the fibre is needed. -/
theorem exists_fibre_element_over_frobenius
    (r : Y ⟶ W) (x : Spec (.of E) ⟶ W) (i : S ⟶ Y)
    (q : S ⟶ Spec (.of E)) [UniversallyOpen q] [GeometricallyIntegral q]
    (h : i ≫ r = q ≫ x) (y : Spec (.of L) ⟶ S) :
    ∃ b : π₁ᵉᵗ(y), IsFieldFrobenius ((y ≫ i) ≫ r) x
      (fundamentalGroupHom r (y ≫ i) (fundamentalGroupHom i y b)) := by
  have := geometricallyConnected_of_geometricallyIrreducible q
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (y ≫ q) (E := E) (𝟙 _)
  obtain ⟨b, rfl⟩ := fundamentalGroupHom_surjective_of_universallyOpen_geometricallyConnected
    q y a
  refine ⟨b, ?_⟩
  have hx : (y ≫ q) ≫ x = (y ≫ i) ≫ r := by rw [Category.assoc, Category.assoc, h]
  have he := (ha.map x).conjAut ((y ≫ i) ≫ r) (eqToIso (congrArg fiber hx))
  rw [Category.id_comp, fundamentalGroupHom_square q x i r h.symm y hx] at he
  exact he

/-- If the base actions agree on a chosen finite cover, a path on the total space
can be adjusted to give the same agreement at the second geometric point. -/
theorem exists_path_matching_base_action [ConnectedSpace Y] (r : Y ⟶ W)
    (z : Spec (.of Ω) ⟶ Y) (y : Spec (.of L) ⟶ Y)
    (hs : Function.Surjective (fundamentalGroupHom r y)) (B : FiniteEtale W)
    (g : π₁ᵉᵗ(z)) (b : π₁ᵉᵗ(y)) (x : Spec (.of E) ⟶ W)
    {a : π₁ᵉᵗ(z ≫ r)} (ha : IsFieldFrobenius (z ≫ r) x a)
    (hg : ∀ v : (fiber (z ≫ r)).obj B, a • v = fundamentalGroupHom r z g • v)
    (hb : IsFieldFrobenius (y ≫ r) x (fundamentalGroupHom r y b)) :
    ∃ s : fiber z ≅ fiber y, ∀ v : (fiber (y ≫ r)).obj B,
      fundamentalGroupHom r y (s.conjAut g) • v = fundamentalGroupHom r y b • v := by
  let t := (nonempty_fiber_iso z y).some
  let p := (pullbackFiberIso r z).symm ≪≫
    Functor.isoWhiskerLeft (pullback r) t ≪≫ pullbackFiberIso r y
  obtain ⟨c, hc⟩ := (ha.conjAut (y ≫ r) p).conjugate hb
  obtain ⟨d, rfl⟩ := hs c
  refine ⟨t ≪≫ d.asIso, fun v ↦ ?_⟩
  have he (u : (fiber (y ≫ r)).obj B) :
      fundamentalGroupHom r y (t.conjAut g) • u = p.conjAut a • u := by
    let w := p.inv.app B u
    have hw : p.hom.app B w = u := ConcreteCategory.congr_hom (p.inv_hom_id_app B) u
    rw [← fundamentalGroupHom_conjAut, ← hw]
    exact (conjAut_smul_fiber p _ w).trans
      ((congrArg (p.hom.app B) (hg w).symm).trans (conjAut_smul_fiber p a w).symm)
  rw [Iso.trans_conjAut, hc]
  change fundamentalGroupHom r y (d * t.conjAut g * d⁻¹) • v = _
  rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, he, mul_smul, mul_smul]

end AlgebraicGeometry.FiniteEtale
