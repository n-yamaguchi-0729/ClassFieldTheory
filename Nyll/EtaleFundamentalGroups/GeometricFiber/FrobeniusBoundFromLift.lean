/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FrobeniusInvariantBound

/-! # A finite quotient bounding invariant characters on a Frobenius class -/

@[expose] public section

universe u v

open CategoryTheory PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

/-- A finite quotient of the base with one prescribed conjugacy class
on which all primary invariant characters of geometric fibres have
uniformly bounded exponent. -/
def HasFrobeniusBoundQuotient {X S : Scheme.{u}} [IsIntegral S] (f : X ⟶ S)
    {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    (b : Spec (.of Λ) ⟶ S) (ℓ d : ℕ) : Prop :=
  ∃ (Q : Type (u + 1)) (_ : Group Q) (_ : Finite Q) (_ : TopologicalSpace Q)
    (_ : DiscreteTopology Q) (δ : π₁ᵉᵗ(b) →ₜ* Q) (c : Q), Function.Surjective δ ∧
      ∀ (A : Type v) [CommGroup A] [TopologicalSpace A] [T2Space A],
        BoundsFibreFrobenius A f b δ c ℓ d

/-- A geometric fibre of the curve over `K` maps to a reference group
by a homomorphism inducing an isomorphism on the bounded abelian quotient.
An arithmetic element realizes the reference action on this image, and
the invariant characters of the reference group satisfy the indicated
bound. No choice of section or of an ambient family is needed. -/
def HasGeometricFrobeniusLift {K : Type u} [Field K] {T : Scheme.{u}}
    (q : T ⟶ Spec (.of K)) (ℓ d : ℕ) : Prop :=
  ∃ (M : Type u) (_ : Field M) (_ : Algebra K M) (_ : IsAlgClosed M)
    (y : GeometricPoint (Limits.pullback (ξ K M) q))
    (H : Type (u + 1)) (_ : Group H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
    (_ : CompactSpace H) (_ : T2Space H) (a : π₁ᵉᵗ(y.hom) →ₜ* H)
    (F : MulAut (TopologicalAbelianization H))
    (g : π₁ᵉᵗ(y.hom ≫ Limits.pullback.snd (ξ K M) q)),
    Function.Bijective (abelianModPowerMap (ℓ ^ (d + 1)) a) ∧
    (let u := fundamentalGroupHom (Limits.pullback.snd (ξ K M) q) y.hom
     ∀ x, ∃ x', u x' = g * u x * g⁻¹ ∧
       F (TopologicalAbelianization.mk _ (a x)) = TopologicalAbelianization.mk _ (a x')) ∧
    ∀ (A : Type v) [CommGroup A] [TopologicalSpace A] [T2Space A],
      InvariantPowerBound A F ℓ d

/-- A lift of the action at one reference point provides a finite base
quotient that controls all geometric primary characters, independently
of the coefficient group. -/
theorem hasFrobeniusBoundQuotient_of_arithmetic_lift
    {X S T : Scheme.{u}} [ConnectedSpace X] [IsIntegral S]
    (f : X ⟶ S) [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    [GeometricallyReduced f] [GeometricallyConnected f]
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) {Λ : Type u} [Field Λ] [IsSepClosed Λ]
    (b : Spec (.of Λ) ⟶ S)
    (V : FiniteEtale X) [IsGalois V] (ℓ d : ℕ) (h : ∀ t : GeometricPoint S,
      TrivializesAbelianQuotients
        ((pullback (Limits.pullback.fst f t.hom)).obj V) (ℓ ^ (d + 1)))
    {K : Type u} [Field K] (w : Spec (.of K) ⟶ S) (q : T ⟶ Spec (.of K))
    (i : T ⟶ X) (hi : IsPullback i q f w)
    (hl : HasGeometricFrobeniusLift.{u, v} q ℓ d) :
    HasFrobeniusBoundQuotient.{u, v} f b ℓ d := by
  obtain ⟨M, _, _, _, y, H, _, _, _, _, _, a, F, g, ha, hg, hF⟩ := hl
  obtain ⟨v⟩ := nonempty_fiber_of_isConnected (fiber (b ≫ s)) V
  obtain ⟨γ, e, he⟩ := exists_relativeBaseQuotient_element_of_arithmetic_lift f s hs b V v
    (ℓ ^ (d + 1)) h w q i hi y a ha F g hg
  let p := pointedFundamentalGroupHom f (b ≫ s) b
    (by rw [Category.assoc, hs, Category.comp_id])
  let U := galoisPointStabilizer V (b ≫ s) v
  let δ := relativeBaseQuotient p U (fundamentalGroupHom s b)
  refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, δ, δ γ,
    relativeBaseQuotient_surjective p U _ (pointedFundamentalGroupHom_rightInverse f s hs b),
    fun A _ _ _ ↦ ?_⟩
  exact boundsFibreFrobenius_of_relative_action f s hs b V v ℓ d h F (hF A) γ e he

end AlgebraicGeometry.FiniteEtale
