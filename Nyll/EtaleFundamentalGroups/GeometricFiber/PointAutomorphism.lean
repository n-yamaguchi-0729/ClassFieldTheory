/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ExtendedFiberGaloisAction
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions

/-! # Detecting connectedness by source automorphisms -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

/-- A single orbit of source automorphisms containing all deck
translates suffices for connectedness after pullback. -/
theorem isConnected_of_deck_conjugacy {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X C : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace C]
    (i : C ⟶ X) (W : FiniteEtale X) [IsGalois W] (w : Spec (.of Ω) ⟶ C)
    (v : Spec (.of Ω) ⟶ W.left) (hv : v ≫ W.hom = w ≫ i)
    (h : ∀ σ : Aut W, ∃ e : Ω ≃+* Ω,
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ w = w ∧
      Spec.map (CommRingCat.ofHom e.toRingHom) ≫ v = v ≫ σ.asIso.hom.left) :
    IsConnected ((pullback i).obj W) := by
  let J := (pullback i).obj W
  let b := (pullbackFiberIso i w).app W
  let y := (fiberObjEquivHom (w ≫ i) W).symm (Over.homMk v hv)
  have hy : (fiberObjEquivHom (w ≫ i) W y).left = v := by
    simp only [y, Equiv.apply_symm_apply]
    rfl
  obtain ⟨x, hx⟩ : ∃ x : (fiber w).obj J, b.hom x = y :=
    (ConcreteCategory.bijective_of_isIso b.hom).surjective y
  have : Nonempty ((fiber w).obj J) := ⟨x⟩
  suffices MulAction.IsPretransitive π₁ᵉᵗ(w) ((fiber w).obj J) from
    FiberFunctor.isConnected_of_isPretransitive (fiber w) J
  apply (MulAction.isPretransitive_iff_base (G := π₁ᵉᵗ(w)) (X := (fiber w).obj J) x).mpr
  intro z
  obtain ⟨σ, hσ⟩ :=
    (evaluation_aut_bijective_of_isGalois (fiber (w ≫ i)) W y).surjective (b.hom z)
  obtain ⟨e, he, he'⟩ := h σ
  let d := Scheme.Spec.mapIso e.toCommRingCatIso.op
  let a : π₁ᵉᵗ(w) := Aut.of (fiberSourceIso w d ≪≫ eqToIso (congrArg fiber he))
  refine ⟨a, (ConcreteCategory.bijective_of_isIso b.hom).injective ?_⟩
  have hb : b.hom (a • x) = (fundamentalGroupHom i w a).asIso.hom.app W (b.hom x) :=
    pullbackFiberIso_hom_fundamentalGroupHom_apply i w a W x
  change (fiber (w ≫ i)).map σ.asIso.hom y = b.hom z at hσ
  rw [hb, hx, ← hσ]
  apply (fiberObjEquivHom (w ≫ i) W).injective
  ext1
  rw [fundamentalGroupHom_point_of_point_action i w a e.toRingHom
      (fun Y t ↦ fiberSourceIso_aut_point w d he Y t),
    ← fiberObjEquivHom_naturality]
  change _ = (fiberObjEquivHom (w ≫ i) W y).left ≫ σ.asIso.hom.left
  rw [hy, he']

end AlgebraicGeometry.FiniteEtale
