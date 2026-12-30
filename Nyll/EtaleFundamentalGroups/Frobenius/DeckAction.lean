/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Elements
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AffineFieldSource

/-! # Frobenius witnesses and deck transformations -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

private theorem exists_path_at
    {C : Type*} [Category C] [GaloisCategory C] {F G : C ⥤ FintypeCat}
    [FiberFunctor G] (s : F ≅ G) (W : C) [IsConnected W]
    (v : F.obj W) (w : G.obj W) :
    ∃ t : F ≅ G, t.hom.app W v = w := by
  obtain ⟨δ, hδ⟩ := MulAction.exists_smul_eq (Aut G) (s.hom.app W v) w
  exact ⟨s ≪≫ δ.asIso, hδ⟩

private theorem conjAut_smul_of_deck
    {C : Type*} [Category C] {F G : C ⥤ FintypeCat}
    (t : F ≅ G) (a : Aut F) (W : C) (v : F.obj W) (d : Aut W)
    (hd : a • v = d • v) :
    t.conjAut a • (t.hom.app W v) = d • (t.hom.app W v) := by
  have h : a.asIso.hom.app W ≫ t.hom.app W =
      t.hom.app W ≫ (t.conjAut a).asIso.hom.app W := by
    simp only [Iso.conjAut_hom, Iso.conj_apply_asHom, NatTrans.comp_app,
      ← Category.assoc, t.hom_inv_id_app, Category.id_comp]
    rfl
  exact (ConcreteCategory.congr_hom h v).symm.trans ((congrArg (t.hom.app W) hd).trans
    (ConcreteCategory.congr_hom (t.hom.naturality d.asIso.hom) v))

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) {E : Type u} [Field E] [Fintype E] (x : Spec (.of E) ⟶ X)

/-- A Frobenius relation on a single lift of a point realizes the given
deck transformation at any specified point of the connected cover. -/
theorem exists_fieldFrobenius_smul_eq_of_lift
    (W : FiniteEtale X) [IsConnected W] (w : (fiber z).obj W) (d : Aut W)
    {K : Type u} [Field K] [Algebra E K] [IsSepClosure E K] [IsSepClosed K]
    (v : Spec (.of K) ⟶ W.left) (hv : v ≫ W.hom = ξ E K ≫ x)
    (hd : v ≫ d.asIso.hom.left = Spec.map (CommRingCat.ofHom
      (FiniteField.frobeniusAlgEquivOfAlgebraic E K).toRingHom) ≫ v) :
    ∃ g : π₁ᵉᵗ(z), IsFieldFrobenius z x g ∧ g • w = d • w := by
  let y := ξ E K ≫ x
  let v' : Over.mk y ⟶ W.toComma := Over.homMk v hv
  let b := (fiberObjEquivHom y W).symm v'
  obtain ⟨s⟩ := nonempty_fiber_iso y z
  obtain ⟨t, ht⟩ := exists_path_at s W b w
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E K
  let a := fieldSourceAbsoluteGaloisHom E K x σ
  have ha : a • b = d • b := by
    apply (fiberObjEquivHom y W).injective
    apply Over.OverMorphism.ext
    change (fiberObjEquivHom y W (a.asIso.hom.app W b)).left =
      (fiberObjEquivHom y W ((fiber y).map d.asIso.hom b)).left
    rw [← fiberObjEquivHom_naturality]
    have he : fiberObjEquivHom y W b = v' := Equiv.apply_symm_apply _ v'
    rw [he]
    dsimp only [a, y]
    rw [fieldSourceAbsoluteGaloisHom_apply_toAut, fundamentalGroupHom_field_fiberLift]
    rw [show fiberObjEquivHom (ξ E K ≫ x) W b = v' from he]
    exact hd.symm
  refine ⟨t.conjAut a, ?_, ?_⟩
  · refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, t, ?_⟩
    have eq : Fintype.ofFinite E = (inferInstance : Fintype E) := Subsingleton.elim _ _
    rw [eq]
    rfl
  · rw [← ht]
    exact conjAut_smul_of_deck t a W b d ha

end AlgebraicGeometry.FiniteEtale
