/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperHomotopyExact
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedFiberPathNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-! # The proper homotopy sequence with an arbitrary fibre square and path -/

public section

universe u

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S Y : Scheme.{u}} [ConnectedSpace S]
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    {k Ω Λ : Type u} [Field k] [IsSepClosed k] [Field Ω] [IsSepClosed Ω] [Field Λ]
    (w : Spec (.of k) ⟶ S) (q : Y ⟶ Spec (.of k)) (j : Y ⟶ X)

/-- Exactness for a geometric fibre presented by any Cartesian square. -/
theorem fundamentalGroupHom_ker_eq_range_of_isPullback (h : IsPullback j q f w)
    (y : Spec (.of Ω) ⟶ Y) :
    (fundamentalGroupHom f (y ≫ j)).toMonoidHom.ker =
      (fundamentalGroupHom j y).toMonoidHom.range := by
  have : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace _ _ _ h
  have : ConnectedSpace ↥(Limits.pullback w f) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst w f)
  let i := Limits.pullback.snd w f
  let e := h.flip.isoIsPullback _ _ (IsPullback.of_hasPullback w f)
  have he : e.hom ≫ i = j :=
    h.flip.isoIsPullback_hom_snd _ _ (IsPullback.of_hasPullback w f)
  have : (finiteEtaleBaseChange e.hom).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isIso e.hom
  have : (pullback e.hom).IsEquivalence := by unfold pullback; infer_instance
  have hs := (fundamentalGroupHom_bijective_of_pullback_isEquivalence e.hom y).surjective
  have hx : (y ≫ e.hom) ≫ i = y ≫ j := by rw [Category.assoc, he]
  have hk (x : Spec (.of Ω) ⟶ X) (h' : (y ≫ e.hom) ≫ i = x) :
      (fundamentalGroupHom f x).toMonoidHom.ker =
        (pointedFundamentalGroupHom i (y ≫ e.hom) x h').toMonoidHom.range := by
    subst x
    exact fundamentalGroupHom_proper_geometricFiber_ker_eq_range f w (y ≫ e.hom)
  have hc := pointedFundamentalGroupHom_comp e.hom i y (y ≫ e.hom) (y ≫ j) rfl hx
  simp only [he] at hc
  rw [hk (y ≫ j) hx]
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨b, (DFunLike.congr_fun hc b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨fundamentalGroupHom e.hom y b, DFunLike.congr_fun hc b⟩

/-- After transporting the fibre map by a path to a fixed base point of
the total space, the image is still exactly the kernel over the base. -/
theorem pointedFundamentalGroupHom_range_after_path_of_isPullback
    (h : IsPullback j q f w) (y : Spec (.of Ω) ⟶ Y) (x : Spec (.of Ω) ⟶ X)
    (hx : y ≫ j = x) (z : Spec (.of Λ) ⟶ X) (b : Spec (.of Λ) ⟶ S)
    (hb : z ≫ f = b) (t : fiber x ≅ fiber z) :
    ((ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
      (pointedFundamentalGroupHom j y x hx)).toMonoidHom.range =
      (pointedFundamentalGroupHom f z b hb).toMonoidHom.ker := by
  subst x
  subst b
  let r := pointedFiberPathMap f (y ≫ j) z ((y ≫ j) ≫ f) (z ≫ f) rfl rfl t
  have hc (a : π₁ᵉᵗ(y ≫ j)) :
      fundamentalGroupHom f z (t.conjAut a) =
        r.conjAut (fundamentalGroupHom f (y ≫ j) a) :=
    pointedFundamentalGroupHom_conjAut_pointedFiberPathMap f
      (y ≫ j) z _ _ rfl rfl t a
  ext g
  obtain ⟨a, rfl⟩ := t.conjAut.surjective g
  change (∃ u, t.conjAut (fundamentalGroupHom j y u) = t.conjAut a) ↔
    fundamentalGroupHom f z (t.conjAut a) = 1
  rw [hc, ← map_one r.conjAut, r.conjAut.injective.eq_iff]
  simp only [t.conjAut.injective.eq_iff]
  exact Subgroup.ext_iff.mp
    (fundamentalGroupHom_ker_eq_range_of_isPullback f w q j h y).symm a

end AlgebraicGeometry.FiniteEtale
