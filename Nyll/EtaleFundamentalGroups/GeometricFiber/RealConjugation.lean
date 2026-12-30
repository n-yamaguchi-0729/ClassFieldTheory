/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.RealPoints
public import Nyll.SchemeTheory.RingTheory.AlgebraicallyClosedLift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SourceIso
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverRange
import Nyll.EtaleFundamentalGroups.Frobenius.Density

/-! # Complex conjugation and the abelianized étale fundamental group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] IsAlgClosed.ulift

/-- The involution of the source of a complex point. -/
def complexInvolution : Spec (.of (ULift.{u} ℂ)) ≅ Spec (.of (ULift.{u} ℂ)) :=
  let h : complexConjugation.{u} ≫ complexConjugation = 𝟙 _ := by
    rw [complexConjugation, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext x
    exact star_star x.down
  ⟨complexConjugation, complexConjugation, h, h⟩

variable {X Y : Scheme.{u}} {x : Spec (.of (ULift.{u} ℂ)) ⟶ X} (hx : IsRealPoint x)

/-- Inertia at a real point, acting on all geometric fibres. -/
def realConjugation : π₁ᵉᵗ(x) :=
  Aut.of (fiberSourceIso x complexInvolution ≪≫ eqToIso (congrArg fiber hx))

theorem realConjugation_point (W : FiniteEtale X) (a : (fiber x).obj W) :
    (fiberObjEquivHom x W (realConjugation hx • a)).left =
      complexConjugation ≫ (fiberObjEquivHom x W a).left :=
  fiberSourceIso_aut_point x complexInvolution hx W a

theorem fundamentalGroupHom_realConjugation (f : X ⟶ Y) :
    fundamentalGroupHom f x (realConjugation hx) = realConjugation (hx.comp f) := by
  apply Aut.ext
  apply Iso.ext
  ext W a
  obtain ⟨b, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective
    ((pullbackFiberIso f x).hom.app W)).mp inferInstance).surjective a
  change (fiber x).obj ((pullback f).obj W) at b
  change (fundamentalGroupHom f x (realConjugation hx)).asIso.hom.app W
    ((pullbackFiberIso f x).hom.app W b) = _
  rw [← pullbackFiberIso_hom_fundamentalGroupHom_apply]
  apply (fiberObjEquivHom (x ≫ f) W).injective
  apply Over.OverMorphism.ext
  change (fiberObjEquivHom (x ≫ f) W ((pullbackFiberIso f x).hom.app W
    (realConjugation hx • b))).left = (fiberObjEquivHom (x ≫ f) W
      (realConjugation (hx.comp f) • (pullbackFiberIso f x).hom.app W b)).left
  rw [pullbackFiberIso_hom_fiberObjEquivHom_left, realConjugation_point,
    realConjugation_point, pullbackFiberIso_hom_fiberObjEquivHom_left]
  exact Category.assoc _ _ _

variable [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X)

/-- The canonical class at any base point. -/
def realSymbol : TopologicalAbelianization π₁ᵉᵗ(z) :=
  abelianBasePoint x z (TopologicalAbelianization.mk _ (realConjugation hx))

omit [ConnectedSpace X] in
theorem realSymbol_map [ConnectedSpace Y] (f : X ⟶ Y) (y : Spec (.of Ω) ⟶ Y) :
    abelianFundamentalGroupHom x f y (TopologicalAbelianization.mk _ (realConjugation hx)) =
      realSymbol (hx.comp f) y := by
  let s := (nonempty_fiber_iso (x ≫ f) y).some
  rw [abelianFundamentalGroupHom_mk x f y s, fundamentalGroupHom_realConjugation,
    realSymbol, abelianBasePoint_mk _ _ s]

theorem realSymbol_self :
    realSymbol hx x = TopologicalAbelianization.mk _ (realConjugation hx) := by
  rw [realSymbol, abelianBasePoint_mk _ _ (Iso.refl _)]
  apply congrArg (TopologicalAbelianization.mk _)
  apply Aut.ext
  rw [Iso.conjAut_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

variable {L : Type u} [Field L] [IsSepClosed L] (W : FiniteEtale X)
    [IsGalois W] [IsMulCommutative (Aut W)] (y : Spec (.of L) ⟶ W.left)

/-- Membership in the image of a cover detects all individual lifts
of this real point, with no choice of component or path. -/
theorem realSymbol_mem_iff :
    realSymbol hx z ∈ (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range ↔
      ∀ v : Spec (.of (ULift.{u} ℂ)) ⟶ W.left, v ≫ W.hom = x → IsRealPoint v := by
  let s := (nonempty_fiber_iso x z).some
  have he (a : (fiber x).obj W) :
      realSymbol hx z ∈ (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range ↔
        IsRealPoint (fiberObjEquivHom x W a).left := by
    rw [realSymbol, abelianBasePoint_mk x z s, ← Subgroup.mem_comap,
      abelianCover_comap_range_eq_stabilizer z W y (s.hom.app W a),
      MulAction.mem_stabilizer_iff, conjAut_smul_fiber]
    rw [show s.hom.app W (realConjugation hx • a) = s.hom.app W a ↔ realConjugation hx • a = a
      from ((ConcreteCategory.isIso_iff_bijective (s.hom.app W)).mp
        inferInstance).injective.eq_iff, IsRealPoint, ← realConjugation_point hx]
    exact ⟨fun h => by rw [h], fun h =>
      (fiberObjEquivHom x W).injective (Over.OverMorphism.ext h)⟩
  constructor
  · intro h v hv
    have ht := (he ((fiberObjEquivHom x W).symm (Over.homMk v hv))).mp h
    rw [Equiv.apply_symm_apply] at ht
    exact ht
  · intro h
    let a : (fiber x).obj W := Classical.arbitrary _
    exact (he a).mpr (h _ (Over.w _))

end AlgebraicGeometry.FiniteEtale
