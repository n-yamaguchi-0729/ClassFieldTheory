/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.UniformBoundedTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-! # Removing the arithmetic part of a bounded representation by a section -/

public section

universe u

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {X Y S : Scheme.{u}} {n : ℕ}

/-- Trivialization is preserved under an isomorphism of covers. -/
theorem TrivializesBoundedQuotients.of_iso {V W : FiniteEtale X}
    (h : V.TrivializesBoundedQuotients n) (e : V ≅ W) :
    W.TrivializesBoundedQuotients n := by
  intro x w σ hσ
  refine h x ((fiber x.hom).map e.inv w) σ ?_
  rw [mulAction_naturality, hσ]

/-- Base change by an equivalence of finite étale categories preserves
trivialization of quotients of bounded order. -/
theorem TrivializesBoundedQuotients.pullback_of_equivalence
    [ConnectedSpace X] [ConnectedSpace Y] {V : FiniteEtale X}
    (h : V.TrivializesBoundedQuotients n) (i : Y ⟶ X) [(pullback i).IsEquivalence] :
    ((pullback i).obj V).TrivializesBoundedQuotients n := by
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
theorem TrivializesBoundedQuotients.of_isPullback
    (f : X ⟶ S) [GeometricallyConnected f] (V : FiniteEtale X)
    (w : GeometricPoint S) (q : Y ⟶ w.source) (i : Y ⟶ X)
    (hi : IsPullback i q f w.hom) {n : ℕ}
    (h : ((pullback (Limits.pullback.fst f w.hom)).obj V).TrivializesBoundedQuotients n) :
    ((pullback i).obj V).TrivializesBoundedQuotients n := by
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
theorem TrivializesBoundedQuotients.of_fibre_square
    (f : X ⟶ S) [GeometricallyConnected f] (V : FiniteEtale X)
    {k : Type u} [Field k] (w : Spec (.of k) ⟶ S)
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X)
    (hi : IsPullback i p f w) (b : GeometricPoint (Spec (.of k)))
    (h : TrivializesBoundedQuotients
      ((pullback (Limits.pullback.fst f (b.map w).hom)).obj V) n) :
    TrivializesBoundedQuotients
      ((pullback (Limits.pullback.snd b.hom p)).obj ((pullback i).obj V)) n := by
  let a := Limits.pullback.snd b.hom p
  have hs : IsPullback (a ≫ i) (Limits.pullback.fst b.hom p) f (b.map w).hom :=
    (IsPullback.of_hasPullback b.hom p).flip.paste_horiz hi
  exact (TrivializesBoundedQuotients.of_isPullback f V (b.map w) _ _ hs h).of_iso
    ((MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) a i).app V)

/-- A stabilizer in the geometric image is tested on the pullback of the
original cover, with the indicated comparison of base points. -/
theorem TrivializesBoundedQuotients.pointed_map_eq_one {V : FiniteEtale Y} {n : ℕ}
    (i : X ⟶ Y) (h : ((pullback i).obj V).TrivializesBoundedQuotients n)
    (x : GeometricPoint X) (y : x.source ⟶ Y) (hxy : x.hom ≫ i = y)
    (w : (fiber y).obj V) (a : π₁ᵉᵗ(x.hom))
    (ha : pointedFundamentalGroupHom i x.hom y hxy a • w = w)
    {A : Type (u + 1)} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    (χ : π₁ᵉᵗ(y) →ₜ* A) (hA : Nat.card A ≤ n) :
    χ (pointedFundamentalGroupHom i x.hom y hxy a) = 1 := by
  subst y
  let e := (pullbackFiberIso i x.hom).hom.app V
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso e).surjective w
  refine h x z a ?_ A hA (χ.comp (fundamentalGroupHom i x.hom))
  apply (ConcreteCategory.bijective_of_isIso e).injective
  exact (pullbackFiberIso_hom_fundamentalGroupHom_apply i x.hom a V z).trans ha

/-- If both a stabilizer element and its arithmetic part stabilize a point,
then any bounded representation trivial on the section kills that element,
provided the geometric pullback trivializes quotients up to the same bound. -/
theorem bounded_map_eq_one_of_geometric_trivialization
    {k : Type u} [Field k] (L : Type u) [Field L] [Algebra k L] [IsAlgClosure k L]
    (p : X ⟶ Spec (.of k)) [IsProper p] [GeometricallyConnected p]
    (s : Spec (.of k) ⟶ X) (hs : s ≫ p = 𝟙 _) (V : FiniteEtale X) (n : ℕ)
    (hgeom : TrivializesBoundedQuotients
      ((pullback (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k L))) p)).obj V)
      n) {A : Type (u + 1)} [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A] :
    let b := Spec.map (CommRingCat.ofHom (algebraMap k L))
    ∀ χ : π₁ᵉᵗ(b ≫ s) →ₜ* A, Nat.card A ≤ n → χ.comp (fundamentalGroupHom s b) = 1 →
      ∀ (w : (fiber (b ≫ s)).obj V) (γ : π₁ᵉᵗ(b ≫ s)), γ • w = w →
        fundamentalGroupHom s b
          (pointedFundamentalGroupHom p (b ≫ s) b
            (by rw [Category.assoc, hs, Category.comp_id]) γ) • w = w → χ γ = 1 := by
  intro b χ hA hχ w γ hγ hw
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  have : ConnectedSpace ↥(Limits.pullback b p) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _
      (IsPullback.of_hasPullback b p).flip
  let i := Limits.pullback.snd b p
  let y := b ≫ s
  have hy : y ≫ p = b := by rw [show y = b ≫ s from rfl, Category.assoc, hs, Category.comp_id]
  let x : GeometricPoint (Limits.pullback b p) :=
    { residueField := L
      hom := Limits.pullback.lift (𝟙 _) y ((Category.id_comp b).trans hy.symm) }
  have hi : x.hom ≫ i = y := Limits.pullback.lift_snd _ _ _
  let F := pointedFundamentalGroupHom p y b hy
  let j := fundamentalGroupHom s b
  have hj : Function.RightInverse j F := pointedFundamentalGroupHom_rightInverse p s hs b
  have hk := pointed_ker_eq_range_of_ker_eq_range i p x.hom y b hi hy
    (fundamentalGroupHom_constantField_ker_eq_range_of_isAlgClosure k L X p x.hom)
  let g := F γ
  have ht : γ / j g ∈ F.toMonoidHom.ker := by
    change F (γ / j g) = 1
    rw [map_div, hj g, div_self']
  rw [show F.toMonoidHom.ker = _ from hk] at ht
  obtain ⟨a, ha⟩ := ht
  have hfix : pointedFundamentalGroupHom i x.hom y hi a • w = w := by
    change pointedFundamentalGroupHom i x.hom y hi a = γ / j g at ha
    rw [ha, div_eq_mul_inv, mul_smul, inv_smul_eq_iff.mpr hw.symm, hγ]
  have he := TrivializesBoundedQuotients.pointed_map_eq_one i hgeom x y hi w a hfix χ hA
  change pointedFundamentalGroupHom i x.hom y hi a = γ / j g at ha
  rw [ha, map_div, show χ (j g) = 1 from DFunLike.congr_fun hχ g, div_one] at he
  exact he

end AlgebraicGeometry.FiniteEtale
