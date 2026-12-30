/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DeckLabels
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.DeckSpecialization

/-! # Reading a nonabelian splitting test on the powers of a deck transformation -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

variable {X Y Z : Scheme.{u}} {D : SplittingRule X} {U : X.Opens}
    {j : Y ⟶ X} {s : Y ⟶ Y} {m : ℕ}

/-- On geometric lifts transformed by the n-th power of s, complete
splitting is exactly divisibility of n by the specified period. -/
def DeckTest (D : SplittingRule X) (U : X.Opens) (j : Y ⟶ X) (s : Y ⟶ Y) (m : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] (v : Spec (.of F) ⟶ X), Set.range v ⊆ U →
    ∀ (n : ℕ) (a : Spec (.of (AlgebraicClosure F)) ⟶ Y),
      a ≫ j = Spec.algebraMap F (AlgebraicClosure F) ≫ v →
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic F
        (AlgebraicClosure F)).toRingHom) ≫ a = a ≫ (End.of s ^ n).asHom →
      (D.splits v ↔ m ∣ n)

theorem DeckTest.comp (h : DeckTest D U j s m) (i : Z ⟶ Y) {r : Z ⟶ Z}
    (hi : r ≫ i = i ≫ s) : DeckTest D U (i ≫ j) r m := by
  intro F _ _ v hv n a ha he
  apply h v hv n (a ≫ i) (by rw [Category.assoc, ha])
  rw [← Category.assoc, he, Category.assoc, intertwine_pow i hi, Category.assoc]

theorem DeckTest.identity (h : DeckTest D U j s m) : DeckTest D U j (𝟙 Y) 1 := by
  intro F _ _ v hv n a ha he
  rw [show End.of (𝟙 Y) = 1 from rfl, one_pow] at he
  exact iff_of_true ((h v hv 0 a ha (by rwa [pow_zero])).mpr (dvd_zero _)) (one_dvd _)

/-- Passage from a cover of the open to a model preserving its restriction. -/
theorem DeckTest.of_pullback {r : Z ⟶ Z} {q : Z ⟶ U} {i : Z ⟶ Y}
    (sq : IsPullback i q j U.ι) (hi : r ≫ i = i ≫ s)
    (he : DeckTest D U (q ≫ U.ι) r m) : DeckTest D U j s m := by
  intro F _ _ x hx n a ha h
  let b := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hb : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨v, hv, -⟩ := sq.exists_lift a (Spec.algebraMap F (AlgebraicClosure F) ≫ b)
    (by rw [Category.assoc, hb, ha])
  apply he x hx n v
  · rw [← sq.w, ← Category.assoc, hv, ha]
  · have := sq.mono_fst_of_mono
    apply (cancel_mono i).mp
    rw [Category.assoc, hv, h, Category.assoc, intertwine_pow i hi, ← Category.assoc, hv]

private theorem left_pow {S : Scheme.{u}} (W : FiniteEtale S) (d : Aut W) (n : ℕ) :
    (End.of d.asIso.hom.left ^ n).asHom = (d ^ n).asIso.hom.left := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, Aut.mul_asIso, ih]
    rfl

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    [IsIntegral U.toScheme] {z : Spec (.of Ω) ⟶ U}

/-- No commutativity is needed. A lift with deck action σ^n has
Frobenius trivial in the quotient precisely when σ^n is the identity. -/
theorem deckTest_of_fits {N : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (h : (D.pull U.ι).Fits N) (W : FiniteEtale U) [IsGalois W] (w : (fiber z).obj W)
    (he : ∀ g : π₁ᵉᵗ(z),
      galoisObjectQuotientMonoidHom (fiber z) π₁ᵉᵗ(z) W w g = 1 ↔ g ∈ N) (σ : Aut W) :
    DeckTest D U (W.hom ≫ U.ι) σ.asIso.hom.left (orderOf σ) := by
  intro F _ _ x hx n a ha hσ
  let b := IsOpenImmersion.lift U.ι x (by rwa [Scheme.Opens.range_ι])
  have hb : b ≫ U.ι = x := IsOpenImmersion.lift_fac _ _ _
  have ha' : a ≫ W.hom = Spec.algebraMap F (AlgebraicClosure F) ≫ b := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, ha, Category.assoc, hb]
  rw [left_pow] at hσ
  obtain ⟨g, hg, hd⟩ := exists_fieldFrobenius_smul_eq_of_lift z b W w (σ ^ n) a ha' hσ.symm
  have heq : galoisObjectQuotientMonoidHom (fiber z) π₁ᵉᵗ(z) W w g =
      MulOpposite.op (σ ^ n) := by
    apply MulOpposite.unop_injective
    apply (evaluationEquivOfIsGalois (fiber z) W w).injective
    exact (galoisObjectQuotientMonoidHom_evaluation (fiber z) π₁ᵉᵗ(z) W w g).trans hd
  have hs := h b hg
  rw [SplittingRule.pull_splits, hb, ← he, heq] at hs
  rw [← hs, orderOf_dvd_iff_pow_eq_one]
  exact MulOpposite.op_injective.eq_iff

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
