/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.UnramifiedExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent
import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeInertia
import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
import Nyll.SchemeTheory.Morphisms.ResidueRoots
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Uniform descent of characters of sufficiently large prime order -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale AlgebraicGeometry.CartierBoundary
open EtaleFundamentalGroups

namespace EtaleFundamentalGroups.CartierBoundary

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    (D : X.EffectiveCartierDivisor) [IsIntegral D.val.supportComplement.toScheme]
    (z : Spec (.of Ω) ⟶ D.val.supportComplement)

include p in
/-- A single bound, independent of the character and of its target, works
at all prime components of a Cartier boundary over a finite field. -/
theorem exists_prime_descent_bound :
    ∃ N : ℕ, ∀ ℓ > N, ℓ.Prime →
      ∀ {T : Type v} [Group T] [TopologicalSpace T] [DiscreteTopology T],
      Nat.card T ∣ ℓ → ∀ a : π₁ᵉᵗ(z) →ₜ* T,
      ∃ χ : π₁ᵉᵗ(z ≫ D.val.supportComplement.ι) →ₜ* T,
        χ.comp (fundamentalGroupHom D.val.supportComplement.ι z) = a := by
  have : IsNoetherian D.val.subscheme := by
    have := LocallyOfFiniteType.isLocallyNoetherian (D.val.subschemeι ≫ p)
    have := QuasiCompact.compactSpace_of_compactSpace (D.val.subschemeι ≫ p)
    exact ⟨⟩
  have : Finite (Component D) :=
    (TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      (α := D.val.subscheme)).to_subtype
  obtain ⟨N, hr⟩ := p.exists_residue_root_bound (componentPoint D)
  refine ⟨max N (ringChar k), ?_⟩
  intro ℓ h hℓ T _ _ _ hT a
  obtain ⟨hn, hc⟩ := max_lt_iff.mp h
  have hu : IsUnit (ℓ : k) := by
    rw [isUnit_iff_ne_zero, Ne, ringChar.spec]
    intro hd
    exact hc.ne (((Nat.dvd_prime hℓ).mp hd).resolve_left (CharP.prime_ringChar k).ne_one)
  have hv (x : X) : IsUnit (ℓ : X.presheaf.stalk x) := by
    let i : k →+* X.presheaf.stalk x :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.presheaf.germ ⊤ x trivial).hom
    simpa only [map_natCast] using hu.map i
  have hreg : D.IsAmbientRegularAlongSupport :=
    fun x _ => Smooth.isRegularLocalRing_stalk_over_spec p x
  obtain ⟨W, hW, w, e, hinj, hq⟩ := exists_galoisObject_discreteCharacter_embedding (fiber z) a
  have hd := (Subgroup.card_dvd_of_injective e hinj).trans hT
  have hw := isBoundaryUnramified_of_no_primitiveRoot D hreg W hW hℓ hd hv (hr ℓ hn)
  have := Smooth.isNormalIntegral_of_isIntegral p
  apply exists_character_descent_of_compactification_kernel D.val.supportComplement.ι z a
  intro g hg
  have hx := kernel_le_boundaryUnramifiedKernelIntersection D hreg z hg
  simp only [boundaryUnramifiedKernelIntersection, Subgroup.mem_iInf] at hx
  rw [← hq, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (hx W hW w hw),
    map_one]

end EtaleFundamentalGroups.CartierBoundary
