/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-! # Geometric trivialization after base change -/

public section

universe u

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {X Y S : Scheme.{u}} {n : ℕ}

/-- Trivialization is preserved under an isomorphism of covers. -/
theorem TrivializesAbelianQuotients.of_iso {V W : FiniteEtale X}
    (h : V.TrivializesAbelianQuotients n) (e : V ≅ W) :
    W.TrivializesAbelianQuotients n := by
  intro x w σ hσ
  refine h x ((fiber x.hom).map e.inv w) σ ?_
  rw [mulAction_naturality, hσ]

/-- Base change by an equivalence of finite étale categories preserves
trivialization of bounded abelian quotients. -/
theorem TrivializesAbelianQuotients.pullback_of_equivalence
    [ConnectedSpace X] [ConnectedSpace Y] {V : FiniteEtale X}
    (h : V.TrivializesAbelianQuotients n) (i : Y ⟶ X) [(pullback i).IsEquivalence] :
    ((pullback i).obj V).TrivializesAbelianQuotients n := by
  intro y w σ hσ A _ _ _ _ hA χ
  let e := fundamentalGroupEquivOfPullbackEquivalence i y.hom
  let t := (pullbackFiberIso i y.hom).hom.app V
  have hs : e σ • t w = t w :=
    (pullbackFiberIso_hom_fundamentalGroupHom_apply i y.hom σ V w).symm.trans (congrArg t hσ)
  have ht := h (y.map i) (t w) (e σ) hs A hA
    (χ.comp (ContinuousMonoidHom.ofClass e.symm))
  change χ (e.symm (e σ)) = 1 at ht
  rwa [e.symm_apply_apply] at ht

/-- The fibre trivialization criterion is independent of the chosen
presentation of a Cartesian square. -/
theorem TrivializesAbelianQuotients.of_isPullback
    (f : X ⟶ S) [GeometricallyConnected f] (V : FiniteEtale X)
    (w : GeometricPoint S) (q : Y ⟶ w.source) (i : Y ⟶ X)
    (hi : IsPullback i q f w.hom) {n : ℕ}
    (h : ((pullback (Limits.pullback.fst f w.hom)).obj V).TrivializesAbelianQuotients n) :
    ((pullback i).obj V).TrivializesAbelianQuotients n := by
  have : ConnectedSpace Y := GeometricallyConnected.geometrically_connectedSpace _ _ _ hi
  have : ConnectedSpace ↥(Limits.pullback f w.hom) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _
      (IsPullback.of_hasPullback f w.hom)
  let e := hi.isoIsPullback _ _ (IsPullback.of_hasPullback f w.hom)
  have he : e.hom ≫ Limits.pullback.fst f w.hom = i :=
    hi.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback f w.hom)
  have : (finiteEtaleBaseChange e.hom).IsEquivalence :=
    isEquivalence_finiteEtaleBaseChange_of_isIso e.hom
  have : (pullback e.hom).IsEquivalence := by unfold pullback; infer_instance
  exact (h.pullback_of_equivalence e.hom).of_iso
    ((MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      e.hom _ i he.symm).symm.app V)

/-- A geometric-fibre trivialization also applies when the fibre is first
taken over a field of definition and then extended to an algebraic closure. -/
theorem TrivializesAbelianQuotients.of_fibre_square
    (f : X ⟶ S) [GeometricallyConnected f] (V : FiniteEtale X)
    {k : Type u} [Field k] (w : Spec (.of k) ⟶ S)
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (hi : IsPullback i p f w) (b : GeometricPoint (Spec (.of k)))
    (h : TrivializesAbelianQuotients
      ((pullback (Limits.pullback.fst f (b.map w).hom)).obj V) n) :
    TrivializesAbelianQuotients
      ((pullback (Limits.pullback.snd b.hom p)).obj ((pullback i).obj V)) n := by
  let a := Limits.pullback.snd b.hom p
  have hs : IsPullback (a ≫ i) (Limits.pullback.fst b.hom p) f (b.map w).hom :=
    (IsPullback.of_hasPullback b.hom p).flip.paste_horiz hi
  exact (TrivializesAbelianQuotients.of_isPullback f V (b.map w) _ _ hs h).of_iso
    ((MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) a i).app V)

end AlgebraicGeometry.FiniteEtale
