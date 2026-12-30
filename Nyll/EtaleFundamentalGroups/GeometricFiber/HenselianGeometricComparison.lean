/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianSpecializationComparison
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianPowerAction
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GenericPointSurjective
public import Nyll.EtaleFundamentalGroups.FiniteEtale.ProperHenselianFullyFaithful
public import Nyll.SchemeTheory.Normalization.Normal

/-! # Comparing generic and closed geometric fibres over a henselian ring -/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian IsLocalRing
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {R : Type u} [CommRing R] [HenselianLocalRing R] [IsDomain R] [IsIntegrallyClosed R]
    {X S Y : Scheme.{u}} [ConnectedSpace X] {K M L : Type u}
    [Field K] [Field M] [Algebra K M] [IsAlgClosure K M] [IsAlgClosed M]
    [Field L] [Algebra (ResidueField R) L] [IsSepClosure (ResidueField R) L] [IsSepClosed L]

local notation "v₀" => Spec.map (CommRingCat.ofHom (residue R))

/-- Comparison of the generic and closed geometric groups over a normal
henselian local base. The original family need only provide a trivializing
cover at the first exponent. -/
theorem exists_henselian_power_comparison
    (f : X ⟶ S) [GeometricallyConnected f] (V : FiniteEtale X) [IsGalois V]
    (ℓ : ℕ) (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) ℓ)
    (g : Y ⟶ Spec (.of R)) [IsProper g] [Flat g] [LocallyOfFinitePresentation g]
    [GeometricallyReduced g] [GeometricallyConnected g]
    (u : Spec (.of R) ⟶ S) (r : Y ⟶ X) (hr : IsPullback r g f u)
    (w : Spec (.of K) ⟶ Spec (.of R)) [IsDominant w] [IsPreimmersion w]
    (y : GeometricPoint (Limits.pullback (ξ K M) (Limits.pullback.snd g w)))
    (z : GeometricPoint (Limits.pullback (ξ (ResidueField R) L) (Limits.pullback.snd g v₀)))
    (ht : ∀ x : TopologicalAbelianization π₁ᵉᵗ(z.hom), x ^ ℓ = 1 → x = 1)
    (σ : Gal(L/ResidueField R)) :
    let p := Limits.pullback.snd g v₀
    let := QuasiCompact.compactSpace_of_compactSpace p
    let := quasiSeparatedSpace_of_quasiSeparated p
    let := GeometricallyConnected.connectedSpace_of_subsingleton
      (Limits.pullback.fst (ξ (ResidueField R) L) p)
    let j := Limits.pullback.snd (ξ K M) (Limits.pullback.snd g w)
    let F := geometricAbelianGaloisAction (ResidueField R) L _ p z.hom σ
    ∃ (a : π₁ᵉᵗ(y.hom) →ₜ* π₁ᵉᵗ(z.hom)) (b : π₁ᵉᵗ(y.hom ≫ j)),
      (∀ m : ℕ, Function.Bijective (abelianModPowerMap (ℓ ^ m) a)) ∧
      ∀ x, ∃ x',
        fundamentalGroupHom j y.hom x' = b * fundamentalGroupHom j y.hom x * b⁻¹ ∧
        F (TopologicalAbelianization.mk _ (a x)) = TopologicalAbelianization.mk _ (a x') := by
  have : ConnectedSpace Y := GeometricallyConnected.connectedSpace g g.isOpenMap
  have : QuasiCompact w := { isCompact_preimage := fun U _ _ ↦ (Set.toFinite (w ⁻¹' U)).isCompact }
  let q := Limits.pullback.snd g w
  let i := Limits.pullback.fst g w
  let i₀ := Limits.pullback.fst g v₀
  let j := Limits.pullback.snd (ξ K M) q
  have : ConnectedSpace ↥(Limits.pullback g v₀) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.snd g v₀)
  have : (pullback i₀).IsEquivalence :=
    pullback_isEquivalence_closedFiber_of_isProper_of_henselianLocalRing g
  refine exists_arithmetic_power_comparison g w q i (IsPullback.of_hasPullback g w) v₀
    _ i₀ (IsPullback.of_hasPullback g v₀) y z
    (fundamentalGroupHom_surjective_of_isPreimmersion_of_isDominant w _)
    (fundamentalGroupHom_bijective_of_pullback_isEquivalence i₀ _).injective ℓ ?_ ht σ
  let t := ((algebraicClosureGeometricPoint K M).map w).map u
  have hp : IsPullback ((j ≫ i) ≫ r) (Limits.pullback.fst (ξ K M) q) f t.hom :=
    ((IsPullback.of_hasPullback (ξ K M) q).flip.paste_horiz
      (IsPullback.of_hasPullback g w)).paste_horiz hr
  exact TrivializesAbelianQuotients.abelianModPowerMk_eq_one_of_composite V j i r
    (TrivializesAbelianQuotients.of_isPullback f V t _ _ hp (h t)) y

end AlgebraicGeometry.FiniteEtale
