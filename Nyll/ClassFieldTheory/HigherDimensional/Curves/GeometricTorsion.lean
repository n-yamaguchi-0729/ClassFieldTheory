/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ConstantDeck
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckFixed
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConstantStageDetection
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticComposite
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticNaturality
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition
public import Nyll.EtaleFundamentalGroups.GaloisCovers.Basic
public import Nyll.ProCGroups.Abelian.AbelianizationPowerKernel
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.IsSepClosed

/-! # Torsion in geometric abelianizations of smooth proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]

section Cover

variable (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "Y" => Limits.pullback c (ξ k K)
local notation "q" => Limits.pullback.snd c (ξ k K)
local notation "p" => Limits.pullback.fst c (ξ k K)

/-- On the degree-`n` constant cover, a detected geometric torsion class
is invariant under all deck transformations, hence has trivial norm. -/
private theorem eq_one_of_injOn_constant_cover
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (hp : y ≫ p = x)
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
    (u : D →ₜ* π₁ᵉᵗ(y)) (n : ℕ) (hn : Module.finrank k K = n) :
    let := isCurve_constantExtension c K
    let v := (pointedFundamentalGroupHom p y x hp).comp u
    Function.Injective v → v.toMonoidHom.range.Normal →
    Set.InjOn (TopologicalAbelianization.map v) {a | a ^ n = 1} →
    ∀ a : TopologicalAbelianization D, a ^ n = 1 →
      abelianArithmetic K (AlgebraicClosure K) q y (TopologicalAbelianization.map u a) = 1 →
      a = 1 := by
  intro hY v hv hr hs a ha hg
  have : Module.Finite k K := .of_finite
  let W := mk p
  have := (‹IsCurve k c›).toIsVariety.toIsIntegral
  have := hY.toIsVariety.toIsIntegral
  obtain ⟨hW, hd⟩ := isGalois_and_natCard_aut_constantCover c K
  let : Fintype (Aut W) := Fintype.ofFinite _
  have hcard : Fintype.card (Aut W) = n :=
    Fintype.card_eq_nat_card.trans (hd.trans hn)
  let g := TopologicalAbelianization.map u a
  have : ConnectedSpace W.left := inferInstanceAs (ConnectedSpace ↥(Y : Scheme.{u}))
  have hfix := abelianFundamentalGroupHom_deck_eq_of_injOn W y x hp hW u n hv hr hs a ha
  have hz : abelianFundamentalGroupHom y p x g = 1 := by
    apply abelianFundamentalGroupHom_eq_one_of_deck_prod_eq_one c K x y g hg
    have hprod : (∏ _σ : Aut W, g) = 1 := by
      rw [Finset.prod_const, Finset.card_univ, hcard]
      exact (map_pow (TopologicalAbelianization.map u) a n).symm.trans
        ((congrArg (TopologicalAbelianization.map u) ha).trans (map_one _))
    exact (Finset.prod_congr rfl fun σ _ ↦ hfix σ).trans hprod
  apply hs ha (one_pow _)
  rw [map_one]
  change TopologicalAbelianization.map ((pointedFundamentalGroupHom p y x hp).comp u) a = 1
  rw [TopologicalAbelianization.map_comp]
  change TopologicalAbelianization.map (pointedFundamentalGroupHom p y x hp) g = 1
  obtain ⟨d, hd⟩ := TopologicalAbelianization.surjective_mk _ g
  rw [← hd]
  exact (abelianFundamentalGroupHom_pointed y p x hp d).symm.trans (by rw [hd]; exact hz)

end Cover

/-- Lift the geometric point and the map from a separably closed base
to a constant cover of the required degree. -/
private theorem eq_one_of_injOn_finite_stage
    {L : Type u} [Field L] [IsSepClosed L] [Algebra k L]
    {T : Scheme.{u}} [ConnectedSpace T] (η : Spec (.of Ω) ⟶ T)
    (i : T ⟶ X) (s : T ⟶ Spec (.of L)) (hi : i ≫ c = s ≫ ξ k L)
    (n : ℕ) [NeZero n] :
    let v := fundamentalGroupHom i η
    Function.Injective v → v.toMonoidHom.range.Normal →
    Set.InjOn (TopologicalAbelianization.map v) {a | a ^ n = 1} →
    ∀ a : TopologicalAbelianization π₁ᵉᵗ(η), a ^ n = 1 → a = 1 := by
  intro v hv hr hs a ha
  have : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  let K := ULift.{u} (FiniteField.Extension k (ringChar k) n)
  have hn : Module.finrank k K = n :=
    ULift.algEquiv.toLinearEquiv.finrank_eq.trans (FiniteField.finrank_extension k _ _)
  have : Module.Finite k K := .of_finite
  let φ : K →ₐ[k] L := IsSepClosed.lift
  let b := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hb : b ≫ ξ k K = ξ k L := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    exact φ.commutes a
  let p := Limits.pullback.fst c (ξ k K)
  let q := Limits.pullback.snd c (ξ k K)
  have : IsCurve K q := isCurve_constantExtension c K
  let r := Limits.pullback.lift i (s ≫ b) (show i ≫ c = (s ≫ b) ≫ ξ k K by
    rw [Category.assoc, hb, hi])
  have hrp : r ≫ p = i := Limits.pullback.lift_fst _ _ _
  have hrq : r ≫ q = s ≫ b := Limits.pullback.lift_snd _ _ _
  let y := η ≫ r
  let x := η ≫ i
  have hp : y ≫ p = x := (Category.assoc η r p).trans (congrArg (η ≫ ·) hrp)
  let u := fundamentalGroupHom r η
  have heq : (pointedFundamentalGroupHom p y x hp).comp u = v := by
    apply ContinuousMonoidHom.ext
    intro d
    exact (pointedFundamentalGroupHom_apply p y x hp _).trans
      (fundamentalGroupHom_comp_of_eq r p i hrp.symm η _ d)
  refine eq_one_of_injOn_constant_cover c K x y hp u n hn ?_ ?_ ?_ a ha ?_
  · rwa [heq]
  · rwa [heq]
  · rwa [heq]
  obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  change abelianArithmetic K (AlgebraicClosure K) q (η ≫ r)
    (TopologicalAbelianization.map (fundamentalGroupHom r η)
      (TopologicalAbelianization.mk _ d)) = 1
  rw [TopologicalAbelianization.map_apply_mk, abelianArithmetic_mk,
    arithmeticFundamentalGroupHom_comp, hrq, ← arithmeticFundamentalGroupHom_comp]
  have h := subsingleton_fundamentalGroup_of_isSepClosed L (η ≫ s)
  rw [h.elim (fundamentalGroupHom s η d) 1, map_one]

variable (L : Type u) [Field L] [Algebra k L] [IsSepClosure k L]
    (η : Spec (.of Ω) ⟶ Limits.pullback (ξ k L) c)
    (n : ℕ) [NeZero n]

/-- A finite power kernel on the geometric abelianization of a smooth
proper geometrically integral curve over a finite field is trivial. -/
theorem geometric_abelianization_pow_injective_of_finite_ker
    [Finite (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(η)) n).ker] :
    Function.Injective (fun a : TopologicalAbelianization π₁ᵉᵗ(η) ↦ a ^ n) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace c
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated c
  have : IsIntegral (Limits.pullback (ξ k L) c) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.fst (ξ k L) c)
  have : IsSepClosed L := IsSepClosure.sep_closed k
  let S := (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(η)) n).ker
  obtain ⟨E, hE, hv, hr, hs⟩ := exists_constantStage_injOn_abelianization k L c η
    (S : Set _) (Set.toFinite _)
  have : Finite E := Module.finite_of_finite k
  let f := Limits.pullback.fst (ξ k E) c
  have : IsIntegral (Limits.pullback (ξ k E) c) :=
    GeometricallyIntegral.isIntegral_of_subsingleton f
  have : IsCurve E f := SmoothOfRelativeDimension.isCurve f
  let i := separableConstantPullbackMap k E L c
  let s := Limits.pullback.fst (ξ k L) c
  have hi : i ≫ f = s ≫ ξ E L := Limits.pullback.lift_fst _ _ _
  apply (injective_iff_map_eq_one
    (powMonoidHom (α := TopologicalAbelianization π₁ᵉᵗ(η)) n)).mpr
  exact eq_one_of_injOn_finite_stage f η i s hi n hv hr hs

/-- Finiteness of the group of geometric characters with values in the
`n`th roots of unity suffices for absence of geometric `n`-torsion. -/
theorem geometric_abelianization_pow_injective_of_finite_characters
    (F : Type*) [Field F] [HasEnoughRootsOfUnity F n]
    [TopologicalSpace (_root_.rootsOfUnity n F)] [DiscreteTopology (_root_.rootsOfUnity n F)]
    [Finite (π₁ᵉᵗ(η) →ₜ* _root_.rootsOfUnity n F)] :
    Function.Injective (fun a : TopologicalAbelianization π₁ᵉᵗ(η) ↦ a ^ n) := by
  have : IsIntegral (Limits.pullback (ξ k L) c) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.fst (ξ k L) c)
  have := finite_abelianization_pow_ker_of_finite_characters π₁ᵉᵗ(η) n F
  exact geometric_abelianization_pow_injective_of_finite_ker c L η n

end HigherDimensionalClassFieldTheory.Curves
