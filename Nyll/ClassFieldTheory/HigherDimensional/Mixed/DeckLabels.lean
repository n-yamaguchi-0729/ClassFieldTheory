/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldInterpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FixedPoint
public import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
import Nyll.EtaleFundamentalGroups.Frobenius.DeckAction

/-! # Detecting a mixed deck character on geometric lifts -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}} {p : X ⟶ Spec (.of (ULift.{u} ℤ))}
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T} {U : X.Opens}

/-- Frobenius values on an open, tested on geometric lifts that transform
by a specified power of an automorphism. -/
def LiftValues (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    [QuasiCompact p] [IsSeparated p] (φ : Classes p →+ T)
    (U : X.Opens) (j : Y ⟶ X) (s : Y ⟶ Y) (t : T) : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] (v : Spec (.of F) ⟶ X), Set.range v ⊆ U →
    ∀ (n : ℕ) (a : Spec (.of (AlgebraicClosure F)) ⟶ Y),
      a ≫ j = Spec.algebraMap F (AlgebraicClosure F) ≫ v →
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic F
        (AlgebraicClosure F)).toRingHom) ≫ a = a ≫ (End.of s ^ n).asHom →
      φ (fieldClass p v) = n • t

variable {j : Y ⟶ X} {s : Y ⟶ Y} {t : T}

/-- Frobenius values pull back under any equivariant morphism. -/
theorem LiftValues.comp (he : LiftValues p φ U j s t)
    (g : Z ⟶ Y) {r : Z ⟶ Z} (h : r ≫ g = g ≫ s) :
    LiftValues p φ U (g ≫ j) r t := by
  intro F _ _ v hv n a ha hh
  apply he v hv n (a ≫ g) (by rw [Category.assoc, ha])
  rw [← Category.assoc, hh, Category.assoc, intertwine_pow g h, Category.assoc]

private theorem left_pow {Y : Scheme.{u}} (W : FiniteEtale Y) (d : Aut W) (n : ℕ) :
    (End.of d.asIso.hom.left ^ n).asHom = (d ^ n).asIso.hom.left := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, Aut.mul_asIso, ih]
    rfl

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [IsIntegral U.toScheme] {z : Spec (.of Ω) ⟶ U}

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

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
