/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Inertia
import Nyll.EtaleFundamentalGroups.Inertia.CartierStalkNormalizationPoint
import Nyll.EtaleFundamentalGroups.Inertia.GaloisNormalizationPointLift
import Nyll.EtaleFundamentalGroups.Inertia.FiniteEtaleNormalizationPoint
import Nyll.EtaleFundamentalGroups.Inertia.FractionFieldSpecNormalization
import Nyll.EtaleFundamentalGroups.Inertia.PrimeInertiaRoot
import Nyll.EtaleFundamentalGroups.LocalGeometry.HeightOne.CartierComponentStalkDVR
public import Mathlib.RingTheory.Invariant.Galois

/-! # Excluding prime-order boundary inertia by residue roots of unity

The geometric point is transported to the fraction field of the
Cartier stalk as in the cyclotomic inversion argument. In prime degree
the injectivity of the map from the component deck group suffices.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open EtaleFundamentalGroups EtaleFundamentalGroups.Inertia
open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

private theorem integralClosurePoint_liesOver
    {R L Ω : Type u} [CommRing R] [Field L] [Field Ω] [Algebra R L]
    (φ : integralClosure R L →+* Ω) (y : Spec (.of Ω) ⟶ Spec (.of R))
    (hy : Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom
      (algebraMap R (integralClosure R L))) = y) :
    (RingHom.ker φ).LiesOver (y (IsLocalRing.closedPoint Ω)).asIdeal := by
  constructor
  rw [← hy]
  change Ideal.comap (algebraMap R (integralClosure R L))
    (Ideal.comap φ (IsLocalRing.maximalIdeal Ω)) =
      Ideal.comap (algebraMap R (integralClosure R L)) (RingHom.ker φ)
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- Bound the full inertia group at a geometric point by a local
calculation at the generic point of the component. All its elements
lift to the same Galois component over the fraction field of the stalk. -/
theorem finiteCoverInertia_card_le
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)
    [ConnectedSpace D.val.supportComplement]
    (W : FiniteEtale D.val.supportComplement) (hW : IsGalois W)
    (E : Component D)
    (z : Spec (.of (AlgebraicClosure (X.residueField (componentPoint D E)))) ⟶
      (W.hom ≫ D.val.supportComplement.ι).normalization)
    (hz : z ≫ (W.hom ≫ D.val.supportComplement.ι).fromNormalization =
        componentGeometricPoint D E)
    (N : ℕ)
    (h : let R : Type u := X.presheaf.stalk (componentPoint D E)
         ∀ [IsDomain R] [IsDiscreteValuationRing R] {K L : Type u}
           [Field K] [Field L] [Algebra R K] [IsFractionRing R K]
           [Algebra K L] [Algebra R L] [IsScalarTower R K L]
           [FiniteDimensional K L] [_root_.IsGalois K L]
           (Q : Ideal (integralClosure R L)) [Q.IsPrime] [Q.LiesOver (IsLocalRing.maximalIdeal R)]
           (μ : Gal(L/K) →* (Aut W)ᵐᵒᵖ), Function.Injective μ →
           let : MulSemiringAction Gal(L/K) (integralClosure R L) :=
             IsIntegralClosure.MulSemiringAction R K L (integralClosure R L)
           Nat.card (Q.inertia Gal(L/K)) ≤ N) :
    Nat.card (finiteCoverInertia D W E z).op ≤ N := by
  let x := componentPoint D E
  have hx_eq : D.val.componentGenericPoint E.val E.property = x :=
    D.val.componentGenericPoint_eq E.val E.property
  let R : Type u := X.presheaf.stalk x
  have hLocal : ∃ hDomain : IsDomain R,
      let : IsDomain R := hDomain
      IsDiscreteValuationRing R := by
    apply Eq.mp (congrArg (fun q : X => ∃ hDomain : IsDomain (X.presheaf.stalk q),
      let : IsDomain (X.presheaf.stalk q) := hDomain
      IsDiscreteValuationRing (X.presheaf.stalk q)) hx_eq)
    exact ⟨isDomain_stalk_componentGenericPoint D hreg E.val E.property,
      isDiscreteValuationRing_stalk_componentGenericPoint D hreg E.val E.property⟩
  obtain ⟨hDomain, hDVR⟩ := hLocal
  let : IsDomain R := hDomain
  let : IsDiscreteValuationRing R := hDVR
  have hx : x ∈ D.val.support := hx_eq ▸ D.val.componentGenericPoint_mem_support E.val E.property
  let Ω := AlgebraicClosure (X.residueField x)
  let y : Spec (.of Ω) ⟶ Spec (X.presheaf.stalk x) :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫ Spec.map (X.residue x)
  have hy : y ≫ X.fromSpecStalk x = componentGeometricPoint D E :=
    Category.assoc _ _ _
  have hyideal : (y (IsLocalRing.closedPoint Ω)).asIdeal = IsLocalRing.maximalIdeal R := by
    change (Spec.map (X.residue x)
      (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω))
        (IsLocalRing.closedPoint Ω))).asIdeal = _
    exact congrArg PrimeSpectrum.asIdeal (Scheme.SpecMap_residue_apply x _)
  obtain ⟨qA, hqA, hfixA⟩ := exists_fractionStalk_normalizationPoint D.val D.property x hx W z y
    (hz.trans hy.symm)
  let F := FractionRing R
  let c := D.property.fractionStalkToSupportComplement x
  let a : Spec (.of F) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R F))
  let xi : Spec (.of (AlgebraicClosure F)) ⟶ Spec (.of F) :=
    Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
  obtain ⟨Z, i, qZ, zZ, w, hi, hZ, hiz, hqZ, hlift⟩ :=
    exists_galoisComponent_normalizationPoint_fixed_lift c xi W hW a qA
  let : Mono i := hi
  let : IsGalois Z := hZ
  let : IsIntegral Z.left := isIntegral_left_of_isConnected_finiteEtale Z
  let K := (Spec (.of F)).functionField
  let L := Z.left.functionField
  let : Algebra K L := finiteEtaleFunctionFieldAlgebra Z
  let : Algebra R K := affineMorphismFunctionFieldAlgebra R a
  let : Algebra R L := affineMorphismFunctionFieldAlgebra R
    ((show Z.left ⟶ Spec (.of F) from Z.hom) ≫ a)
  let : IsScalarTower R K L := finiteEtaleMorphism_functionField_isScalarTower R a Z
  let : IsFractionRing R K := affineMorphismFunctionFieldAlgebra_isFractionRing R F
  let : FiniteDimensional K L := finiteDimensional_functionField_of_finiteEtale_isConnected Z
  let : _root_.IsGalois K L := isGalois_functionField_of_isGalois_finiteEtale Z hZ
  obtain ⟨φ, hφbase, hφfix⟩ :=
    exists_finiteEtaleMorphism_normalizationPoint_inertia_iff R a Z qZ
  let Q := RingHom.ker φ
  have : Q.IsPrime := RingHom.ker_isPrime φ
  have : Q.LiesOver (IsLocalRing.maximalIdeal R) := by
    have h : Q.LiesOver (y (IsLocalRing.closedPoint Ω)).asIdeal :=
      integralClosurePoint_liesOver (R := R) (L := L) (Ω := Ω)
        φ y (hφbase.trans (hqZ.trans hqA))
    exact Eq.mp (congrArg (fun P : Ideal R => Q.LiesOver P) hyideal) h
  let e : (Aut Z)ᵐᵒᵖ ≃* Gal(L/K) := finiteEtaleAutOpFunctionFieldMulEquiv Z hZ
  let μ : Gal(L/K) →* (Aut W)ᵐᵒᵖ :=
    (FiniteEtale.galoisPullbackComponentQuotientMonoidHom c xi W hW w Z i zZ hiz hZ hi).comp
      e.symm.toMonoidHom
  have hinj : Function.Injective μ :=
    (FiniteEtale.galoisPullbackComponentQuotientMonoidHom_injective
      c xi W hW w Z i zZ hiz hZ hi).comp e.symm.injective
  let H : Subgroup Gal(L/K) :=
    let : MulSemiringAction Gal(L/K) (integralClosure R L) :=
      IsIntegralClosure.MulSemiringAction R K L (integralClosure R L)
    Q.inertia Gal(L/K)
  have hle : (finiteCoverInertia D W E z).op ≤ H.map μ := by
    intro ρ hρ
    let σ : finiteCoverInertia D W E z := ⟨ρ.unop, hρ⟩
    have hσfixed : z ≫ normalizationEndomorphism (W.hom ≫ D.val.supportComplement.ι)
        σ.val.asIso.hom.left (by
          rw [← Category.assoc]
          exact congrArg (fun t => t ≫ D.val.supportComplement.ι) σ.val.asIso.hom.w) = z :=
      σ.property
    obtain ⟨τ, hτimage, hτfixed⟩ := hlift σ.val ((hfixA σ.val).mpr hσfixed)
    have hτmem : finiteEtaleAutFunctionFieldAlgEquiv Z τ ∈ Q.inertia Gal(L/K) :=
      (hφfix τ).mpr hτfixed
    have hτmemLocal :
        let : MulSemiringAction Gal(L/K) (integralClosure R L) :=
          IsIntegralClosure.MulSemiringAction R K L (integralClosure R L)
        finiteEtaleAutFunctionFieldAlgEquiv Z τ ∈ Q.toAddSubgroup.inertia Gal(L/K) := by
      have hcanonical := Ideal.mem_inertia.mp hτmem
      have hsmul (b : integralClosure R L) :
          (galRestrict R K L (integralClosure R L)) (finiteEtaleAutFunctionFieldAlgEquiv Z τ) b =
            (finiteEtaleAutFunctionFieldAlgEquiv Z τ) • b := by
        apply Subtype.ext
        exact algebraMap_galRestrict_apply R (finiteEtaleAutFunctionFieldAlgEquiv Z τ) b
      intro hAction
      apply Ideal.mem_inertia.mpr
      intro b
      change (galRestrict R K L (integralClosure R L))
        (finiteEtaleAutFunctionFieldAlgEquiv Z τ) b - b ∈ Q
      rw [hsmul b]
      exact hcanonical b
    have hμ : μ (finiteEtaleAutFunctionFieldAlgEquiv Z τ) = MulOpposite.op σ.val := by
      change (FiniteEtale.galoisPullbackComponentQuotientMonoidHom c xi W hW w Z i zZ hiz hZ hi)
        (e.symm (e (MulOpposite.op τ))) = _
      rw [e.symm_apply_apply]
      exact hτimage
    exact ⟨_, hτmemLocal, hμ⟩
  have : Finite (H.map μ) := Finite.of_surjective _
    (μ.subgroupMap_surjective H)
  refine (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hle)).trans ?_
  rw [Subgroup.card_map_of_injective hinj]
  exact h Q μ hinj

/-- A prime degree Galois cover has no boundary inertia when the degree
is invertible and no generic point of the boundary contains the
corresponding primitive root of unity. -/
theorem isBoundaryUnramified_of_no_primitiveRoot
    (D : X.EffectiveCartierDivisor) (hreg : D.IsAmbientRegularAlongSupport)
    [ConnectedSpace D.val.supportComplement]
    (W : FiniteEtale D.val.supportComplement) (hW : IsGalois W)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hd : Nat.card (Aut W)ᵐᵒᵖ ∣ ℓ)
    (hu : ∀ x : X, IsUnit (ℓ : X.presheaf.stalk x))
    (hr : ∀ E : Component D,
      ¬ ∃ ζ : X.residueField (componentPoint D E), IsPrimitiveRoot ζ ℓ) :
    IsBoundaryUnramified D W := by
  intro E z hz
  have : Finite (Aut W)ᵐᵒᵖ := Nat.finite_of_card_ne_zero
    (fun he ↦ hℓ.ne_zero (zero_dvd_iff.mp (he ▸ hd)))
  have h := finiteCoverInertia_card_le D hreg W hW E z hz 1 (by
    intro R _ _ K L _ _ _ _ _ _ _ _ _ Q _ _ μ hinj hA
    have hc := (Subgroup.card_dvd_of_injective μ hinj).trans hd
    have ht : Q.inertia Gal(L/K) = ⊥ := by
      apply eq_bot_iff.mpr
      intro τ hτ
      exact prime_galois_inertia_eq_one Q hℓ (hu (componentPoint D E)) hc (hr E) τ hτ
    rw [ht, Subgroup.card_bot])
  exact Subgroup.op_injective ((Subgroup.eq_bot_of_card_le _ h).trans Subgroup.op_bot.symm)

end EtaleFundamentalGroups.CartierBoundary
