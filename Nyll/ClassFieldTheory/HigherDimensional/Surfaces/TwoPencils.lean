/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.PencilInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.ExtensionDescent
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Centre
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilCover
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange

/-! # Interpolation by two pencils of coprime degrees -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

/-- After two constant extensions of degree prime to the given prime, the pullback
of a primary character vanishing at the chosen point factors through reciprocity.
The second pencil is chosen only after the first interpolating open is known. -/
theorem exists_extension_character
    {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p] [GeometricallyIntegral p]
    (hp : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (x : closedPoints X) {ℓ : ℕ} (hℓ : ℓ.Prime) (hx : Nat.Coprime (p.residueDegree x.val) ℓ)
    (χ : ChowZero p →+ T) (hχ : IsPrimaryCharacter ℓ χ)
    (hχx : χ (ChowZero.classOf p (ZeroCycle.point x)) = 0) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) ℓ ∧
      ∃ (P : Scheme.{u}) (_ : IsIntegral P) (q : P ⟶ Spec (.of K)) (_ : IsProper q)
        (r : P ⟶ X) (_ : IsFinite r), IsPullback r q p (ξ k K) ∧
      ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : Algebra K L),
        Nat.Coprime (Module.finrank K L) ℓ ∧
        ∃ (Q : Scheme.{u}) (_ : IsIntegral Q) (t : Q ⟶ Spec (.of L)) (_ : IsProper t)
          (s : Q ⟶ P) (_ : IsFinite s), IsPullback s t q (ξ K L) ∧
        ∃ (A : Type u) (_ : Field A) (_ : IsSepClosed A) (z : Spec (.of A) ⟶ Q),
          let _ : TopologicalSpace T := ⊥
          ∃ ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →ₜ+ T,
            ψ.toAddMonoidHom.comp (reciprocity t z) =
              χ.comp (ChowZero.intrinsicPush t p (s ≫ r)) := by
  obtain ⟨K, _, _, _, hc, P, r, q, hr, y, F, hry, -, hF, hG⟩ :=
    exists_twoPencils_coprime_of_closedPoint p hp hd x ℓ hℓ.pos hx
  have hq := hp.of_isPullback hr
  have : IsProper q := isProper_of_isProjectiveMorphism q hq
  have : Smooth q := MorphismProperty.of_isPullback (P := @Smooth) hr inferInstance
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hr inferInstance
  have : IsIntegral P := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsFinite r :=
    MorphismProperty.of_isPullback (P := @IsFinite) hr.flip (ZeroCycle.finite_specMap K)
  have hdq := (topologicalKrullDim_baseChange k K r q p hr).trans hd
  let θ := χ.comp (ChowZero.intrinsicPush q p r)
  have hθ : IsPrimaryCharacter ℓ θ := primary_intrinsicPush hχ q r
  have hσ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ F.W) :
      θ (ChowZero.fieldPoint q ((w ≫ F.σ) ≫ F.i)) = 0 := by
    dsimp only [θ]
    rw [AddMonoidHom.comp_apply, ChowZero.intrinsicPush_fieldPoint]
    apply zero_of_fieldPoint_over hχx
    intro a
    exact (congrArg r.base (hF (w a))).trans hry
  obtain ⟨O, hO, hU, hu⟩ := exists_interpolating_open_of_pencil hq hdq F θ hσ hℓ hθ
  obtain ⟨L, _, _, _, hc', Q, s, t, hs, G, hGσ, hcov⟩ := hG O hO
  have ht := hq.of_isPullback hs
  have : IsProper t := isProper_of_isProjectiveMorphism t ht
  have : Smooth t := MorphismProperty.of_isPullback (P := @Smooth) hs inferInstance
  have : GeometricallyIntegral t :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) hs inferInstance
  have : IsIntegral Q := GeometricallyIntegral.isIntegral_of_subsingleton t
  have : IsFinite s :=
    MorphismProperty.of_isPullback (P := @IsFinite) hs.flip (ZeroCycle.finite_specMap L)
  have hs' : Surjective (ξ K L) :=
    ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Surjective s := MorphismProperty.of_isPullback (P := @Surjective) hs.flip hs'
  have hdt := (topologicalKrullDim_baseChange K L s t q hs).trans hdq
  let η := θ.comp (ChowZero.intrinsicPush t q s)
  have hη : IsPrimaryCharacter ℓ η := primary_intrinsicPush hθ t s
  have hτ (E : Type u) [Field E] [Finite E] (w : Spec (.of E) ⟶ G.W) :
      η (ChowZero.fieldPoint t ((w ≫ G.σ) ≫ G.i)) = 0 := by
    dsimp only [η, θ]
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ChowZero.intrinsicPush_fieldPoint,
      ChowZero.intrinsicPush_fieldPoint]
    apply zero_of_fieldPoint_over hχx
    intro a
    exact (congrArg r.base (hGσ (w a))).trans hry
  obtain ⟨V, hV, _, hv⟩ := exists_interpolating_open_of_pencil ht hdt G η hτ hℓ hη
  obtain ⟨_, hu'⟩ := hu.exists_preimage t s
  refine ⟨K, inferInstance, inferInstance, inferInstance, hc, P, inferInstance, q,
    inferInstance, r, inferInstance, hr, L, inferInstance, inferInstance, inferInstance,
    hc', Q, inferInstance, t, inferInstance, s, inferInstance, hs, ?_⟩
  rw [ChowZero.intrinsicPush_comp q p r t s]
  exact exists_character_of_pencil_cover ht hdt G V hu' hv (hcov V hV)

end HigherDimensionalClassFieldTheory.Surfaces
