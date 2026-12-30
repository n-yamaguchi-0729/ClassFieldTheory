/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFibreImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FibreGaloisAction

/-! # Realizing a comparison action over a smaller open

The original closed point need not survive a later shrinking. Only its
arithmetic lift on the geometric generic fibre is needed to construct a
distinguished element in the new finite quotient of the base.
-/

public section

universe u

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S T : Scheme.{u}} [ConnectedSpace X]

/-- If a cover of the total space detects bounded quotients on a
geometric fibre, every intermediate space through which that fibre maps
detects them on the level of the fundamental group. -/
theorem TrivializesAbelianQuotients.abelianModPowerMk_eq_one_of_composite
    {Y Z : Scheme.{u}} (V : FiniteEtale X) [IsGalois V] (u : Y ⟶ T) (i : T ⟶ Z) (r : Z ⟶ X)
    {n : ℕ} (h : ((pullback ((u ≫ i) ≫ r)).obj V).TrivializesAbelianQuotients n)
    (y : GeometricPoint Y) (x : π₁ᵉᵗ(y.hom))
    (hx : fundamentalGroupHom i (y.hom ≫ u) (fundamentalGroupHom u y.hom x) = 1) :
    abelianModPowerMk _ n x = 1 := by
  let a := y.hom ≫ u
  let b := a ≫ i
  let z := b ≫ r
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber z) V
  have hy : y.hom ≫ ((u ≫ i) ≫ r) = z := by
    rw [← Category.assoc, ← Category.assoc]
  refine abelianModPowerMk_eq_one_after_path V z v _ h y z hy (Iso.refl _) x ?_
  rw [← pointedFundamentalGroupHom_comp (u ≫ i) r y.hom b z (Category.assoc _ _ _).symm rfl,
    ← pointedFundamentalGroupHom_comp u i y.hom a b rfl rfl]
  change (Iso.refl (fiber z)).conjAut (fundamentalGroupHom r b
    (fundamentalGroupHom i a (fundamentalGroupHom u y.hom x))) ∈ galoisPointStabilizer V z v
  change fundamentalGroupHom i a (fundamentalGroupHom u y.hom x) = 1 at hx
  rw [hx, map_one, map_one]
  exact one_mem _

/-- A geometric power quotient identified with that of an arithmetic
fibre acquires the action of an element of the common finite base quotient
whenever its automorphism is induced by arithmetic conjugation. -/
theorem exists_relativeBaseQuotient_element_of_arithmetic_lift
    [ConnectedSpace S] (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    (b : Spec (.of Λ) ⟶ S)
    (V : FiniteEtale X) [IsGalois V] (v : (fiber (b ≫ s)).obj V)
    (n : ℕ) (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients ((pullback (Limits.pullback.fst f t.hom)).obj V) n)
    {K M : Type u} [Field K] [Field M] [Algebra K M] [IsAlgClosed M]
    (w : Spec (.of K) ⟶ S) (q : T ⟶ Spec (.of K))
    (i : T ⟶ X) (hi : IsPullback i q f w)
    (y : GeometricPoint (Limits.pullback (ξ K M) q))
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (a : π₁ᵉᵗ(y.hom) →ₜ* H) (ha : Function.Bijective (abelianModPowerMap n a))
    (F : MulAut (TopologicalAbelianization H))
    (g : π₁ᵉᵗ(y.hom ≫ Limits.pullback.snd (ξ K M) q))
    (hg : let u := fundamentalGroupHom (Limits.pullback.snd (ξ K M) q) y.hom
      ∀ x, ∃ x', u x' = g * u x * g⁻¹ ∧
        F (TopologicalAbelianization.mk _ (a x)) = TopologicalAbelianization.mk _ (a x')) :
    let p := pointedFundamentalGroupHom f (b ≫ s) b
      (by rw [Category.assoc, hs, Category.comp_id])
    let U := galoisPointStabilizer V (b ≫ s) v
    let δ := relativeBaseQuotient p U (fundamentalGroupHom s b)
    let ρ := quotientConjugationAbelianModPower (relativeKernelImage p U) n
    ∃ (γ : π₁ᵉᵗ(b)) (d : abelianModPower H n ≃* abelianModPower (relativeKernelImage p U) n),
      ∀ x, d (powerQuotientAction n F x) = ρ (δ γ) (d x) := by
  intro p U δ ρ
  let u := Limits.pullback.snd (ξ K M) q
  let c := (algebraicClosureGeometricPoint K M).map w
  have hj : IsPullback (u ≫ i) (Limits.pullback.fst (ξ K M) q) f c.hom :=
    (IsPullback.of_hasPullback (ξ K M) q).flip.paste_horiz hi
  have hgeom := TrivializesAbelianQuotients.of_isPullback f V c _ _ hj (h c)
  let t := (nonempty_fiber_iso ((y.hom ≫ u) ≫ i) (b ≫ s)).some
  obtain ⟨e, he⟩ := exists_abelianModPower_equiv_of_fibre f s hs b V v c.hom
    _ _ hj n hgeom y ((y.hom ≫ u) ≫ i) (Category.assoc _ _ _).symm t
  let d := (ContinuousMonoidHom.ofClass (continuousConjAut t)).comp
    (fundamentalGroupHom i (y.hom ≫ u))
  refine ⟨p (d g), exists_power_equiv_of_comparison n a ha e F (ρ (δ (p (d g)))) ?_⟩
  intro x
  obtain ⟨x', hx, hF⟩ := hg x
  refine ⟨x', hF, he (d g) x x' ?_⟩
  rw [← pointedFundamentalGroupHom_comp u i y.hom (y.hom ≫ u) _ rfl rfl]
  let j := fundamentalGroupHom u y.hom
  change d (j x') = d g * d (j x) * (d g)⁻¹
  change j x' = g * j x * g⁻¹ at hx
  rw [hx, map_mul, map_mul, map_inv]

end AlgebraicGeometry.FiniteEtale
