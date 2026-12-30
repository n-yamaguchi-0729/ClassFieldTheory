/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Galois.Decomposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoverPointStabilizerAfterPath
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FixedPointSections
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackFiberPoint
public import Nyll.ProCGroups.Abelian.AbelianModPowerDetection
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # Finite covers trivializing bounded abelian quotients

A stabilizer criterion implies vanishing of all bounded characters after
pullback to schemes lifting to the cover. We also show that one Galois
object represents all points of a given cover after arbitrary base change.
-/

@[expose] public section

universe u v

open CategoryTheory PreGaloisCategory TopologicalSpace ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S : Scheme.{u}}

/-- Stabilizers of points of `V` map trivially to all finite abelian
quotients annihilated by `n`. -/
def TrivializesAbelianQuotients (V : FiniteEtale X) (n : ℕ) : Prop :=
  ∀ (x : GeometricPoint X) (z : (fiber x.hom).obj V) (σ : π₁ᵉᵗ(x.hom)), σ • z = z →
    ∀ (A : Type u) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      (∀ a : A, a ^ n = 1) → ∀ χ : π₁ᵉᵗ(x.hom) →ₜ* A, χ σ = 1

/-- The target may be an arbitrary T₁ abelian group. It suffices to bound
the exponent of the image, for example for circle-valued characters. -/
theorem TrivializesAbelianQuotients.map_eq_one {V : FiniteEtale X} {n : ℕ}
    (h : V.TrivializesAbelianQuotients n) (x : GeometricPoint X)
    (z : (fiber x.hom).obj V) (σ : π₁ᵉᵗ(x.hom)) (hσ : σ • z = z)
    {A : Type v} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (χ : π₁ᵉᵗ(x.hom) →ₜ* A) (hχ : ∀ a, χ a ^ n = 1) : χ σ = 1 :=
  ProCGroups.Abelian.map_eq_one_of_abelianModPowerMk_eq_one n σ
    (ProCGroups.Abelian.abelianModPowerMk_eq_one_of_finite_quotients n σ (h x z σ hσ)) χ hχ

/-- A lift of a morphism provides a point fixed by its entire monodromy image. -/
theorem exists_fixed_of_lift (V : FiniteEtale X) {Y : Scheme.{u}} [ConnectedSpace Y]
    (i : Y ⟶ X) (j : Y ⟶ V.left) (hj : j ≫ V.hom = i)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ Y) :
    ∃ z : (fiber (y ≫ i)).obj V, ∀ σ : π₁ᵉᵗ(y), fundamentalGroupHom i y σ • z = z := by
  have hs : ∃ s : Y ⟶ ((pullback i).obj V).left, s ≫ ((pullback i).obj V).hom = 𝟙 Y :=
    ⟨Limits.pullback.lift j (𝟙 Y) (hj.trans (Category.id_comp i).symm),
      Limits.pullback.lift_snd _ _ _⟩
  obtain ⟨w, hw⟩ := (exists_section_iff_exists_fiber_fixed y ((pullback i).obj V)).mp hs
  let e := (pullbackFiberIso i y).hom.app V
  exact ⟨e w, fun σ ↦ (pullbackFiberIso_hom_fundamentalGroupHom_apply i y σ V w).symm.trans
    (congrArg e (hw σ))⟩

/-- Pulling back to a connected scheme mapping to the given cover kills
every such character. This applies in particular to each component of the
cover without choosing a base point on any other component. -/
theorem TrivializesAbelianQuotients.comp_eq_one {V : FiniteEtale X} {n : ℕ}
    (h : V.TrivializesAbelianQuotients n) {Y : Scheme.{u}} [ConnectedSpace Y]
    (i : Y ⟶ X) (j : Y ⟶ V.left) (hj : j ≫ V.hom = i)
    (y : GeometricPoint Y) {A : Type u} [CommGroup A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] (hA : ∀ a : A, a ^ n = 1)
    (χ : π₁ᵉᵗ(y.hom ≫ i) →ₜ* A) : χ.comp (fundamentalGroupHom i y.hom) = 1 := by
  obtain ⟨z, hz⟩ := exists_fixed_of_lift V i j hj y.hom
  ext σ
  exact h (y.map i) z (fundamentalGroupHom i y.hom σ) (hz σ) A hA χ

/-- One Galois object represents the fibre of `V` at every point, even
after arbitrary base change. Here we record surjectivity of evaluation,
the part needed for trivializing permutation actions. -/
theorem exists_galois_representative_on_pullbacks [ConnectedSpace X] (V : FiniteEtale X) :
    ∃ W : FiniteEtale X, IsGalois W ∧
      ∀ {T : Scheme.{u}} (i : T ⟶ X) (x : GeometricPoint T)
        (w : (fiber x.hom).obj ((pullback i).obj W))
        (v : (fiber x.hom).obj ((pullback i).obj V)),
        ∃ j : W ⟶ V, (fiber x.hom).map ((pullback i).map j) w = v := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  let t := X.algClosedPoint a
  let F := fiber t.hom
  obtain ⟨W, z, hW, hrep⟩ := exists_galois_representative F V
  refine ⟨W, hW, ?_⟩
  intro T i x w v
  obtain ⟨r⟩ := nonempty_fiber_iso t.hom (x.hom ≫ i)
  let e : pullback i ⋙ fiber x.hom ≅ F := pullbackFiberIso i x.hom ≪≫ r.symm
  obtain ⟨g, hg⟩ := evaluation_aut_surjective_of_isGalois F W (e.hom.app W w) z
  obtain ⟨j, hj⟩ := hrep.surjective (e.hom.app V v)
  refine ⟨g.asIso.hom ≫ j, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app V)).injective
  refine (NatTrans.naturality_apply e.hom (g.asIso.hom ≫ j) w).trans ?_
  rw [F.map_comp, FintypeCat.comp_apply]
  exact (congrArg (F.map j) hg).trans hj

variable [ConnectedSpace X] {Y : Scheme.{u}} {Λ : Type u} [Field Λ] [IsSepClosed Λ]

/-- The open normal subgroup cut out by a point of a Galois cover. -/
noncomputable def galoisPointStabilizer (V : FiniteEtale X) [IsGalois V]
    (z : Spec (.of Λ) ⟶ X) (v : (fiber z).obj V) : OpenNormalSubgroup π₁ᵉᵗ(z) :=
  { toOpenSubgroup := ⟨MulAction.stabilizer π₁ᵉᵗ(z) v, stabilizer_isOpen _ v⟩
    isNormal' := stabilizer_normal_of_isGalois (fiber z) V v }

/-- One stabilizer on the total space suffices to test a geometric
monodromy element after transporting its image along any path. -/
theorem TrivializesAbelianQuotients.abelianModPowerMk_eq_one_after_path
    (V : FiniteEtale X) [IsGalois V] (z : Spec (.of Λ) ⟶ X) (v : (fiber z).obj V)
    (j : Y ⟶ X) {n : ℕ} (h : ((pullback j).obj V).TrivializesAbelianQuotients n)
    (y : GeometricPoint Y) (x : y.source ⟶ X) (hx : y.hom ≫ j = x)
    (t : fiber x ≅ fiber z) (a : π₁ᵉᵗ(y.hom))
    (ha : t.conjAut (pointedFundamentalGroupHom j y.hom x hx a) ∈
      galoisPointStabilizer V z v) : abelianModPowerMk π₁ᵉᵗ(y.hom) n a = 1 := by
  subst x
  let w := (t.app V).inv v
  have hw : fundamentalGroupHom j y.hom a • w = w := by
    change fundamentalGroupHom j y.hom a ∈ MulAction.stabilizer π₁ᵉᵗ(y.hom ≫ j) w
    unfold w
    rw [stabilizer_of_fiberIso_inv V _ _ t v]
    exact ha
  let e := (pullbackFiberIso j y.hom).hom.app V
  obtain ⟨u, hu⟩ : ∃ u : (fiber y.hom).obj ((pullback j).obj V), e u = w :=
    (ConcreteCategory.bijective_of_isIso e).surjective w
  have hfix : a • u = u := by
    apply (ConcreteCategory.bijective_of_isIso e).injective
    refine (pullbackFiberIso_hom_fundamentalGroupHom_apply j y.hom a V u).trans ?_
    change fundamentalGroupHom j y.hom a • e u = e u
    rwa [hu]
  exact abelianModPowerMk_eq_one_of_finite_quotients n a (h y u a hfix)

end AlgebraicGeometry.FiniteEtale
