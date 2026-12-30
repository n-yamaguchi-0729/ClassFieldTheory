/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.BoundaryInertia
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DeckLabels
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.UnramifiedExtension
import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent
import Nyll.SchemeTheory.LocalGeometry.Normality

/-! # Extending a Wiesend character across a Cartier boundary -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.CartierBoundary

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsAffine X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p]
    [IsSeparated p] [QuasiCompact p]
    (hX : IsRegular X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)
    (D : X.EffectiveCartierDivisor) [IsIntegral D.val.supportComplement.toScheme]
    (z : Spec (.of Ω) ⟶ D.val.supportComplement)

local notation "A" y:max => Additive (TopologicalAbelianization π₁ᵉᵗ(y))

include hX hφ in
/-- Frobenius interpolation on the complement of a Cartier divisor
forces descent through the ambient fundamental group. -/
theorem exists_descent_of_matches (ψ : A z →+ T) (hc : Continuous ψ)
    (he : Matches p φ D.val.supportComplement.ι ψ) :
    ∃ χ : π₁ᵉᵗ(z ≫ D.val.supportComplement.ι) →ₜ* Multiplicative T,
      ∀ g : π₁ᵉᵗ(z), (χ (fundamentalGroupHom D.val.supportComplement.ι z g)).toAdd =
        ψ (Additive.ofMul (TopologicalAbelianization.mk _ g)) := by
  let b : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative T :=
    ⟨ψ.toMultiplicativeRight, hc⟩
  let a := b.comp (TopologicalAbelianization.mkₜ _)
  obtain ⟨W, hW, w, e, hinj, hq⟩ := exists_galoisObject_discreteCharacter_embedding (fiber z) a
  have hu : IsBoundaryUnramified D W := by
    apply boundaryUnramified_of_liftValues p hX φ hφ D W
    intro σ
    refine ⟨(e (MulOpposite.op σ)).toAdd, ?_, ?_,
      he.liftValues W w e (fun g => congrArg Multiplicative.toAdd (DFunLike.congr_fun hq g)) σ⟩
    · intro h
      apply MulOpposite.op_injective
      apply hinj
      exact (show e (MulOpposite.op σ) = 1 from h).trans e.map_one.symm
    · rw [← toAdd_pow, ← map_pow, ← MulOpposite.op_pow, pow_orderOf_eq_one,
        MulOpposite.op_one, map_one, toAdd_one]
  have hreg : D.IsAmbientRegularAlongSupport :=
    fun x _ => ((isRegular_iff_regular_stalks _).mp hX).2 x
  have hk : (fundamentalGroupHom D.val.supportComplement.ι z).toMonoidHom.ker ≤
      a.toMonoidHom.ker := by
    intro g hg
    have h := kernel_le_boundaryUnramifiedKernelIntersection D hreg z hg
    simp only [boundaryUnramifiedKernelIntersection, Subgroup.mem_iInf] at h
    rw [← hq, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (h W hW w hu),
      map_one]
  have := isNormal_of_isRegular X hX
  have : IsNormalIntegral X := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  obtain ⟨χ, hχ⟩ :=
    exists_character_descent_of_compactification_kernel D.val.supportComplement.ι z a hk
  exact ⟨χ, fun g => congrArg Multiplicative.toAdd (DFunLike.congr_fun hχ g)⟩

include hX hφ in
/-- The descended character still interpolates all field values, including
those on the divisor itself. -/
theorem exists_matches_of_boundary (ψ : A z →+ T) (hc : Continuous ψ)
    (he : Matches p φ D.val.supportComplement.ι ψ) :
    ∃ χ : A (z ≫ D.val.supportComplement.ι) →+ T, Continuous χ ∧ Matches p φ (𝟙 X) χ := by
  obtain ⟨χ, hχ⟩ := exists_descent_of_matches p hX φ hφ D z ψ hc he
  let U := D.val.supportComplement
  let f := TopologicalAbelianization.lift χ
  refine ⟨f.toMonoidHom.toAdditiveLeft, f.continuous,
    matches_of_open p φ hφ p (𝟙 X) (p.arithmetic_regular_iff.mp hX) _ f.continuous U
      ((genericPoint_specializes (z (IsLocalRing.closedPoint Ω)).val).mem_open U.isOpen
        (z (IsLocalRing.closedPoint Ω)).property) ?_⟩
  intro F _ _ x hx
  let v := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hv : v ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z v
  rw [Category.comp_id, ← hv, ← (hg.map U.ι).abelian]
  exact (hχ g).trans ((congrArg (fun b => ψ (Additive.ofMul b)) hg.abelian).trans (he v))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
