/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleOverLimit
public import StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Spreading finite étale covers from a local base

Apply finite étale descent along an affine inverse system after changing
base along a quasi-compact, quasi-separated morphism. The resulting
Cartesian square keeps track of the projection, so the descended cover can
subsequently be restricted to geometric fibres.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- A finite étale cover of the family over the local scheme at `z`
spreads to a finite étale cover of the family over an affine neighbourhood
of `z`. The neighbourhood may be chosen after the cover. -/
theorem exists_finiteEtale_model_of_fromSpecStalk {S X : Scheme.{u}} (f : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] (z : S)
    (Z : FiniteEtaleOver (pullback (S.fromSpecStalk z) f)) :
    ∃ (U : S.Opens) (hz : z ∈ U) (g : pullback (S.fromSpecStalk z) f ⟶ pullback U.ι f),
      IsAffineOpen U ∧
      IsPullback g (pullback.fst (S.fromSpecStalk z) f) (pullback.fst U.ι f)
        (U.fromSpecStalkOfMem z hz) ∧
      ∃ V : FiniteEtaleOver (pullback U.ι f), Nonempty (Z ≅ (finiteEtaleBaseChange g).obj V) := by
  let D := affineOpenNhdsDiagram S z
  let q : D ⟶ (Functor.const _).obj S :=
    { app := fun W ↦ Scheme.Opens.ι (X := S) W.obj.val
      naturality := fun W W' a ↦ by
        dsimp [D]
        rw [Scheme.homOfLE_ι, Category.comp_id] }
  have hq (W : AffineOpenNhds S z) :
      (specStalkCone S z).π.app W ≫ q.app W = S.fromSpecStalk z :=
    Scheme.Opens.fromSpecStalkOfMem_ι (X := S) W.obj.val z W.obj.property
  let c := Over.liftCone D q (specStalkCone S z) (S.fromSpecStalk z) hq
  have hc : IsLimit c :=
    Over.isLimitLiftCone D q (specStalkCone S z) _ hq (isLimitSpecStalkCone S z)
  let F := Over.pullback f ⋙ Over.forget X
  let B := Over.lift D q ⋙ F
  let C : Cone B := F.mapCone c
  have {i j : AffineOpenNhds S z} (a : i ⟶ j) : IsAffineHom (B.map a) := by
    change IsAffineHom (((Over.pullback f).map ((Over.lift D q).map a)).left)
    exact MorphismProperty.overPullbackMap f ((Over.lift D q).map a)
      (inferInstanceAs (IsAffineHom ((affineOpenNhdsDiagram S z).map a)))
  have (i : AffineOpenNhds S z) : CompactSpace (B.obj i) := by
    have : CompactSpace (D.obj i) :=
      inferInstanceAs (CompactSpace ((affineOpenNhdsDiagram S z).obj i))
    let u : D.obj i ⟶ S := q.app i
    exact inferInstanceAs (CompactSpace ↥(pullback u f))
  have (i : AffineOpenNhds S z) : QuasiSeparatedSpace (B.obj i) := by
    have : IsAffine (D.obj i) :=
      inferInstanceAs (IsAffine ((affineOpenNhdsDiagram S z).obj i))
    let u : D.obj i ⟶ S := q.app i
    exact (show QuasiSeparatedSpace ↥(pullback u f) from
      quasiSeparatedSpace_of_quasiSeparated (pullback.fst u f))
  let Z' : FiniteEtaleOver C.pt := Z
  have hC : IsLimit C := isLimitOfPreserves F hc
  obtain ⟨i, V, hV⟩ :=
    exists_finiteEtale_model B C hC Z'
  let U : S.Opens := i.obj.val
  let g : pullback (S.fromSpecStalk z) f ⟶ pullback U.ι f := C.π.app i
  have hs : g ≫ pullback.snd U.ι f = pullback.snd (S.fromSpecStalk z) f :=
    pullback.lift_snd _ _ _
  have ht : g ≫ pullback.fst U.ι f =
      pullback.fst (S.fromSpecStalk z) f ≫ U.fromSpecStalkOfMem z i.obj.property :=
    pullback.lift_fst _ _ _
  refine ⟨U, i.obj.property, g, i.property, ?_, V, hV⟩
  refine IsPullback.of_right ?_ ht (IsPullback.of_hasPullback U.ι f).flip
  rw [hs, Scheme.Opens.fromSpecStalkOfMem_ι]
  exact (IsPullback.of_hasPullback (S.fromSpecStalk z) f).flip

end AlgebraicGeometry
