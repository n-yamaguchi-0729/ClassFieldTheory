/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.BoundaryInertia
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DeckLabels
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.UnramifiedExtension
import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Extending a Wiesend character across a Cartier boundary -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups EtaleFundamentalGroups.CartierBoundary

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsAffine X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)
    (D : X.EffectiveCartierDivisor) [IsIntegral D.val.supportComplement.toScheme]
    (z : Spec (.of Ω) ⟶ D.val.supportComplement)

local notation "A" y:max => Additive (TopologicalAbelianization π₁ᵉᵗ(y))

include ht hφ in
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
    apply boundaryUnramified_of_liftValues p ht φ hφ D W
    intro σ
    refine ⟨(e (MulOpposite.op σ)).toAdd, ?_,
      he.liftValues W w e (fun g => congrArg Multiplicative.toAdd (DFunLike.congr_fun hq g)) σ⟩
    intro h
    apply MulOpposite.op_injective
    apply hinj
    exact (show e (MulOpposite.op σ) = 1 from h).trans e.map_one.symm
  have hreg : D.IsAmbientRegularAlongSupport :=
    fun x _ => Smooth.isRegularLocalRing_stalk_over_spec p x
  have hk : (fundamentalGroupHom D.val.supportComplement.ι z).toMonoidHom.ker ≤
      a.toMonoidHom.ker := by
    intro g hg
    have h := kernel_le_boundaryUnramifiedKernelIntersection D hreg z hg
    simp only [boundaryUnramifiedKernelIntersection, Subgroup.mem_iInf] at h
    rw [← hq, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (h W hW w hu),
      map_one]
  have := Smooth.isNormalIntegral_of_isIntegral p
  obtain ⟨χ, hχ⟩ :=
    exists_character_descent_of_compactification_kernel D.val.supportComplement.ι z a hk
  exact ⟨χ, fun g => congrArg Multiplicative.toAdd (DFunLike.congr_fun hχ g)⟩

include ht hφ in
/-- The descended character still interpolates all field values, including
those on the divisor itself. -/
theorem exists_matches_of_boundary (ψ : A z →+ T) (hc : Continuous ψ)
    (he : Matches p φ D.val.supportComplement.ι ψ) :
    ∃ χ : A (z ≫ D.val.supportComplement.ι) →+ T, Continuous χ ∧ Matches p φ (𝟙 X) χ := by
  obtain ⟨χ, hχ⟩ := exists_descent_of_matches p ht φ hφ D z ψ hc he
  let U := D.val.supportComplement
  let f := TopologicalAbelianization.lift χ
  refine ⟨f.toMonoidHom.toAdditiveLeft, f.continuous,
    matches_of_open p ht φ hφ p (𝟙 X) (Category.id_comp _) _ f.continuous U
      ⟨_, (z (IsLocalRing.closedPoint Ω)).property⟩ ?_⟩
  intro F _ _ x hx
  let v := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hv : v ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z v
  rw [Category.comp_id, ← hv, ← (hg.map U.ι).abelian]
  exact (hχ g).trans ((congrArg (fun b => ψ (Additive.ofMul b)) hg.abelian).trans (he v))

end HigherDimensionalClassFieldTheory.Wiesend
