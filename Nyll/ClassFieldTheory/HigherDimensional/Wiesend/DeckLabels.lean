/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FieldInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TwistSpecialization
public import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
import Nyll.EtaleFundamentalGroups.Frobenius.DeckAction

/-! # Reading character values from geometric lifts -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

private theorem left_pow {Y : Scheme.{u}} (W : FiniteEtale Y) (d : Aut W) (n : ℕ) :
    (End.of d.asIso.hom.left ^ n).asHom = (d ^ n).asIso.hom.left := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, Aut.mul_asIso, ih]
    rfl

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T}
    {U : X.Opens} [IsIntegral U.toScheme] {z : Spec (.of Ω) ⟶ U}

/-- The pointed quotient takes the value of a deck transformation as
soon as it agrees with Frobenius at one geometric lift. -/
theorem Matches.liftValues
    {ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ T} (h : Matches p φ U.ι ψ)
    (W : FiniteEtale U) [IsGalois W] (w : (fiber z).obj W)
    (e : (Aut W)ᵐᵒᵖ →* Multiplicative T)
    (he : ∀ g : π₁ᵉᵗ(z), (e (galoisObjectQuotientMonoidHom (fiber z) π₁ᵉᵗ(z) W w g)).toAdd =
      ψ (Additive.ofMul (TopologicalAbelianization.mk _ g))) (σ : Aut W) :
    LiftValues p φ U (W.hom ≫ U.ι) σ.asIso.hom.left (e (MulOpposite.op σ)).toAdd := by
  intro F _ _ x hx n a ha hσ
  let b := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hb : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have ha' : a ≫ W.hom = ξ F (AlgebraicClosure F) ≫ b := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, ha, Category.assoc, hb]
  rw [left_pow] at hσ
  obtain ⟨g, hg, hd⟩ := exists_fieldFrobenius_smul_eq_of_lift z b W w (σ ^ n) a ha' hσ.symm
  have heq : galoisObjectQuotientMonoidHom (fiber z) π₁ᵉᵗ(z) W w g =
      MulOpposite.op (σ ^ n) := by
    apply MulOpposite.unop_injective
    apply (evaluationEquivOfIsGalois (fiber z) W w).injective
    exact (galoisObjectQuotientMonoidHom_evaluation (fiber z) π₁ᵉᵗ(z) W w g).trans hd
  rw [← hb, ← h b, ← hg.abelian, ← he, heq, MulOpposite.op_pow, map_pow,
    toAdd_pow]

end HigherDimensionalClassFieldTheory.Wiesend
