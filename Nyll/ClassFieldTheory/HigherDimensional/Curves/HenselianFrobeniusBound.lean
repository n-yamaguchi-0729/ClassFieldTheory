/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Curves.GeometricCurveTorsion
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.FrobeniusInvariant
public import Nyll.EtaleFundamentalGroups.GeometricFiber.HenselianGeometricComparison
public import Nyll.EtaleFundamentalGroups.StrictHenselian.HenselianBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusBoundFromLift

/-! # A bounded Frobenius lift over the generic point of a family of curves -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale AlgebraicCurve

namespace HigherDimensionalClassFieldTheory.Curves

open EtaleFundamentalGroups.StrictHenselian IsLocalRing

variable {X S : Scheme.{u}} [ConnectedSpace X] (f : X ⟶ S)
    [GeometricallyConnected f] (V : FiniteEtale X) [IsGalois V]
    (ℓ : ℕ) [Fact ℓ.Prime] (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients
        ((FiniteEtale.pullback (Limits.pullback.fst f t.hom)).obj V) ℓ)

include h in
/-- On a henselian chart with finite residue field, use the closed
fibre to bound the invariant characters. The action lifts to the
arithmetic fundamental group of the generic fibre. -/
theorem exists_frobenius_lift_over_henselian
    {R : Type u} [CommRing R] [HenselianLocalRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Finite (ResidueField R)] {Y : Scheme.{u}} (g : Y ⟶ Spec (.of R)) [IsProper g]
    [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    (u : Spec (.of R) ⟶ S) (r : Y ⟶ X) (hr : IsPullback r g f u)
    {K : Type u} [Field K] (w : Spec (.of K) ⟶ Spec (.of R))
    [IsDominant w] [IsPreimmersion w] :
    ∃ d : ℕ, HasGeometricFrobeniusLift.{u, v} (Limits.pullback.snd g w) ℓ d := by
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  have : GeometricallyIntegral g := Smooth.geometricallyIntegral_of_geometricallyConnected g
  let k := ResidueField R
  let L := AlgebraicClosure k
  let M := AlgebraicClosure K
  let v₀ := Spec.map (CommRingCat.ofHom (residue R))
  let p := Limits.pullback.snd g v₀
  let q := Limits.pullback.snd g w
  have : CompactSpace ↥(Limits.pullback g v₀) := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace ↥(Limits.pullback g v₀) := quasiSeparatedSpace_of_quasiSeparated p
  have : ConnectedSpace ↥(Limits.pullback (ξ K M) q) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ K M) q)
  have : ConnectedSpace ↥(Limits.pullback (ξ k L) p) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.fst (ξ k L) p)
  obtain ⟨a⟩ := (inferInstance : Nonempty ↥(Limits.pullback (ξ K M) q))
  obtain ⟨b⟩ := (inferInstance : Nonempty ↥(Limits.pullback (ξ k L) p))
  let y := (Limits.pullback (ξ K M) q).algClosedPoint a
  let z := (Limits.pullback (ξ k L) p).algClosedPoint b
  let := Fintype.ofFinite k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  let F := geometricAbelianGaloisAction k L _ p z.hom σ
  obtain ⟨d, hd⟩ := exists_pow_bound_frobenius_invariant.{u, v} p L z.hom ℓ
  have ht := geometric_curve_eq_one_of_pow_eq_one p L z ℓ
  obtain ⟨α, γ, hα, hγ⟩ := exists_henselian_power_comparison f V ℓ h g u r hr w y z ht σ
  refine ⟨d, M, inferInstance, inferInstance, inferInstance, y, π₁ᵉᵗ(z.hom),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, α, F, γ,
    hα (d + 1), hγ, ?_⟩
  intro A _ _ _
  exact hd (A := A)

include h in
/-- A single cover detecting the geometric abelian quotients modulo
`ℓ` yields a generic fibre with a bounded arithmetic lift. Its field
maps dominantly to the base, so the lift survives any further shrinking. -/
theorem exists_frobenius_lift_over_generic_point
    [IsIntegral S] [IsNormalIntegral S] [IsProper f] [SmoothOfRelativeDimension 1 f]
    (a : S) [Finite (S.residueField a)] :
    ∃ (K : Type u) (_ : Field K) (w : Spec (.of K) ⟶ S) (_ : IsDominant w)
      (Y : Scheme.{u}) (q : Y ⟶ Spec (.of K)) (i : Y ⟶ X) (d : ℕ),
      IsPullback i q f w ∧ HasGeometricFrobeniusLift.{u, v} q ℓ d := by
  obtain ⟨R, _, _, _, _, _, u, hu⟩ := exists_henselian_chart a
  let B := Spec (.of R)
  let t := B.fromSpecStalk (genericPoint B)
  have : IsDominant t := AlgebraicGeometry.isDominant_fromSpecStalk_genericPoint B
  let r := Limits.pullback.fst f u
  let g := Limits.pullback.snd f u
  let hr := IsPullback.of_hasPullback f u
  obtain ⟨d, hd⟩ := exists_frobenius_lift_over_henselian.{u, v} f V ℓ h g u r hr t
  exact ⟨B.functionField, inferInstance, t ≫ u, inferInstance, Limits.pullback g t,
    Limits.pullback.snd g t, Limits.pullback.fst g t ≫ r, d,
    (IsPullback.of_hasPullback g t).paste_horiz hr, hd⟩

end HigherDimensionalClassFieldTheory.Curves
