/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFibreTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticTrivialization
public import Nyll.EtaleFundamentalGroups.GaloisCategories.PointStabilizerMorphism
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup.FiberComparison

/-! # Killing bounded arithmetic characters trivial on a section

Given a Galois cover `V` trivializing the geometric characters of a
family `f` with section `s`, take a common Galois refinement of `V` and
its pullback along the retraction `f ≫ s`. The second projection forces the
arithmetic part of a stabilizer element to stabilize the first projection.
-/

@[expose] public section

universe u v

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

variable {X Y S : Scheme.{u}}

/-- A common Galois refinement with the pullback of the given cover by
an endomorphism, without requiring that pullback to be connected. -/
theorem exists_galois_refinement_with_pullback [ConnectedSpace X] (V : FiniteEtale X)
    [IsGalois V] (e : X ⟶ X) :
    ∃ W : FiniteEtale X, IsGalois W ∧ Nonempty (W ⟶ V) ∧
      Nonempty (W ⟶ (pullback e).obj V) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  let x := X.algClosedPoint a
  let F := fiber x.hom
  obtain ⟨z⟩ := nonempty_fiber_of_isConnected F V
  obtain ⟨y⟩ := nonempty_fiber_of_isConnected (fiber (x.hom ≫ e)) V
  let y' := (pullbackFiberIso e x.hom).inv.app V y
  let p := (fiberBinaryProductEquiv F V ((pullback e).obj V)).symm (z, y')
  obtain ⟨W, j, hW⟩ := exists_hom_from_galois_of_fiber_nonempty F _ ⟨p⟩
  exact ⟨W, hW, ⟨j ≫ Limits.prod.fst⟩, ⟨j ≫ Limits.prod.snd⟩⟩

private theorem exists_fixed_pointed_of_fixed {L : Type u} [Field L]
    (i : Y ⟶ X) (y : Spec (.of L) ⟶ Y) (x : Spec (.of L) ⟶ X) (hx : y ≫ i = x)
    (V : FiniteEtale X) (γ : π₁ᵉᵗ(y)) (z : (fiber y).obj ((pullback i).obj V))
    (hz : γ • z = z) :
    ∃ w : (fiber x).obj V, pointedFundamentalGroupHom i y x hx γ • w = w := by
  subst x
  let t := (pullbackFiberIso i y).hom.app V
  exact ⟨t z, (pullbackFiberIso_hom_fundamentalGroupHom_apply i y γ V z).symm.trans
    (congrArg t hz)⟩

private theorem fixed_all_of_pullback_galois [ConnectedSpace X]
    (V : FiniteEtale X) [IsGalois V] (i : Y ⟶ X) {L : Type u} [Field L] [IsSepClosed L]
    (y : Spec (.of L) ⟶ Y) (a : π₁ᵉᵗ(y)) (v : (fiber y).obj ((pullback i).obj V))
    (hv : a • v = v) (w : (fiber y).obj ((pullback i).obj V)) : a • w = w := by
  let t := (pullbackFiberIso i y).hom.app V
  let c := fundamentalGroupHom i y a
  have hc : c • t v = t v :=
    (pullbackFiberIso_hom_fundamentalGroupHom_apply i y a V v).symm.trans (congrArg t hv)
  apply (ConcreteCategory.bijective_of_isIso t).injective
  refine (pullbackFiberIso_hom_fundamentalGroupHom_apply i y a V w).trans ?_
  exact (stabilizer_eq_of_isGalois (fiber (y ≫ i)) V (t v) (t w)).le hc

/-- The retraction in a fibre is compatible with pulling back the global
retraction. -/
private noncomputable def pullbackRetractionIso (f : X ⟶ S) (s : S ⟶ X)
    (V : FiniteEtale X) {k : Type u} [Field k] (w : Spec (.of k) ⟶ S)
    (p : Y ⟶ Spec (.of k)) (i : Y ⟶ X) (hi : IsPullback i p f w)
    (r : Spec (.of k) ⟶ Y) (hr : r ≫ i = w ≫ s) :
    (pullback i).obj ((pullback (f ≫ s)).obj V) ≅
      (pullback p).obj ((pullback r).obj ((pullback i).obj V)) := by
  have he : i ≫ f ≫ s = p ≫ r ≫ i := by rw [← Category.assoc, hi.w, Category.assoc, hr]
  exact ((MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      i (f ≫ s)).symm.app V) ≪≫
    (MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤)
      p (r ≫ i) _ he).app V ≪≫
    (pullback p).mapIso
      ((MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) r i).app V)

/-- A cover of the total space annihilates all arithmetic characters
of exponent dividing `n` on each fibre that are trivial on the section.
An element stabilizing any point of the pulled-back cover lies in the
kernel of every such character. -/
def TrivializesSectionCharacters (f : X ⟶ S) (s : S ⟶ X) (n : ℕ) (W : FiniteEtale X) : Prop :=
  ∀ {k : Type u} [Field k] (w : Spec (.of k) ⟶ S)
    {T : Scheme.{u}} (p : T ⟶ Spec (.of k)) [IsProper p] [GeometricallyConnected p]
    (i : T ⟶ X) (_ : IsPullback i p f w)
    (r : Spec (.of k) ⟶ T), r ≫ p = 𝟙 _ → r ≫ i = w ≫ s →
    ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosure k L]
      (A : Type v) [CommGroup A] [TopologicalSpace A] [T1Space A],
      let b := Spec.map (CommRingCat.ofHom (algebraMap k L))
      ∀ χ : π₁ᵉᵗ(b ≫ r) →ₜ* A, (∀ a, χ a ^ n = 1) → χ.comp (fundamentalGroupHom r b) = 1 →
        ∀ (z : (fiber (b ≫ r)).obj ((pullback i).obj W)) (γ : π₁ᵉᵗ(b ≫ r)),
          γ • z = z → χ γ = 1

/-- One Galois refinement kills all bounded arithmetic characters trivial
on the section, simultaneously for every field-valued point of the base. -/
theorem exists_uniform_arithmetic_trivializer [ConnectedSpace X]
    (f : X ⟶ S) [GeometricallyConnected f] (s : S ⟶ X) (n : ℕ)
    (V : FiniteEtale X) [IsGalois V] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n) :
    ∃ W : FiniteEtale X, IsGalois W ∧ Nonempty (W ⟶ V) ∧
      TrivializesSectionCharacters.{u, v} f s n W := by
  obtain ⟨W, hW, ⟨α⟩, ⟨β⟩⟩ := exists_galois_refinement_with_pullback V (f ≫ s)
  refine ⟨W, hW, ⟨α⟩, ?_⟩
  intro k _ w T p _ _ i hi r hr hr' L _ _ _ A _ _ _ b χ hA hχ z γ hγ
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed k
  let t := algebraicClosureGeometricPoint k L
  have hgeom := TrivializesAbelianQuotients.of_fibre_square f V w p i hi t (h (t.map w))
  let F := fiber (b ≫ r)
  let a := (pullback i).map α
  let d := (pullback i).map β ≫ (pullbackRetractionIso f s V w p i hi r hr').hom
  have hfix (Z : FiniteEtale T) (j : (pullback i).obj W ⟶ Z) :
      γ • F.map j z = F.map j z :=
    (mulAction_naturality F γ j z).trans (congrArg (F.map j) hγ)
  refine arithmetic_character_eq_one_of_geometric_trivialization L p r hr
    ((pullback i).obj V) n hgeom χ hA hχ (F.map a z) γ (hfix _ a) ?_
  have hb : (b ≫ r) ≫ p = b := by rw [Category.assoc, hr, Category.comp_id]
  let g := pointedFundamentalGroupHom p (b ≫ r) b hb γ
  obtain ⟨u, hu⟩ := exists_fixed_pointed_of_fixed p _ b hb
    ((pullback r).obj ((pullback i).obj V)) γ (F.map d z) (hfix _ d)
  obtain ⟨v, hv⟩ := exists_fixed_pointed_of_fixed r b (b ≫ r) rfl
    ((pullback i).obj V) g u hu
  exact fixed_all_of_pullback_galois V i (b ≫ r) (fundamentalGroupHom r b g) v hv _

end AlgebraicGeometry.FiniteEtale
