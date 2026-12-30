/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveLabel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenFibre
import Nyll.SchemeTheory.Morphisms.SmoothCurve

/-! # Characters on proper fibres associated to abelian covering data -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

theorem CurveLabel.primary_bound {k : Type u} [Field k] [Finite k] {Y : Scheme.{u}}
    {c : Y ⟶ Spec (.of k)} [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    {D : SplittingRule Y} (L : CurveLabel c D) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : D.HasPoints) (hp : D.IsPrimary ℓ) : ∃ n : ℕ, ∀ a, ℓ ^ n • L.label a = 0 := by
  have hn : D.Exponent (Nat.card L.Values) :=
    fun x => (L.test x _).mpr card_nsmul_eq_zero'
  obtain ⟨n, he⟩ := hp.bound h hℓ (n := Nat.card L.Values) Nat.card_pos.ne' hn
  exact ⟨n, L.bound he⟩

variable {E : Type u} [Field E] [Finite E]
    {X S A : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

variable (D : SplittingRule A)

/-- A multiple of the label on the open fibre is unramified on its proper model. -/
def FibreLabel (w : Spec (.of E) ⟶ S) (m : ℕ) : Prop :=
  ∀ {Y V : Scheme.{u}} (q : Y ⟶ Spec (.of E)) (i : Y ⟶ X), IsPullback i q f w →
    ∀ (a : V ⟶ A) [IsFinite a] (l : V ⟶ Y) [IsOpenImmersion l], IsPullback a l j i →
      ∀ [IsCurve E (l ≫ q)] [SmoothOfRelativeDimension 1 (l ≫ q)],
        ∃ L : CurveLabel (l ≫ q) (D.pull a), curveUnits (l ≫ q) ≤ (m • L.label).ker

variable (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)

include hs r in
omit [QuasiCompact r] [LocallyOfFiniteType r] [QuasiCompact j] in
/-- The normalized character on the proper fibre evaluates the
splitting order of the marked point and retains every global exponent. -/
theorem exists_data_fibre_character (hp : D.HasPoints) (ht : (D.pull s).Trivial)
    (t : Spec (.of E) ⟶ A) {m : ℕ} (h : FibreLabel f j D ((t ≫ j) ≫ f) m) :
    let z := ξ E (AlgebraicClosure E)
    let w := (t ≫ j) ≫ f
    ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (q : Y ⟶ Spec (.of E))
      (_ : IsProper q) (_ : SmoothOfRelativeDimension 1 q)
      (_ : GeometricallyConnected q) (i : Y ⟶ X) (u x : Spec (.of E) ⟶ Y)
      (Q : Type (u + 1)) (_ : CommGroup Q) (_ : TopologicalSpace Q) (_ : DiscreteTopology Q)
      (χ : π₁ᵉᵗ(z ≫ u) →ₜ* Q) (a : π₁ᵉᵗ(z ≫ u)),
      IsPullback i q f w ∧ u ≫ q = 𝟙 _ ∧ u ≫ i = w ≫ s ≫ j ∧ x ≫ i = t ≫ j ∧
      χ.comp (fundamentalGroupHom u z) = 1 ∧ IsFieldFrobenius (z ≫ u) x a ∧
      (∀ n : ℕ, D.After (n * m) t ↔ χ a ^ n = 1) ∧
      (∀ n : ℕ, D.Exponent n → ∀ g, χ g ^ n = 1) ∧
      (∀ ℓ : ℕ, ℓ.Prime → D.IsPrimary ℓ → ∃ d : ℕ, ∀ g, χ g ^ (ℓ ^ d) = 1) := by
  intro z w
  let Y := Limits.pullback f w
  let q := Limits.pullback.snd f w
  let i := Limits.pullback.fst f w
  let u := Limits.pullback.lift (w ≫ s ≫ j) (𝟙 _) (f := f) (g := w)
    (by rw [Category.assoc, Category.assoc s, hs, Category.comp_id, Category.id_comp])
  let x := Limits.pullback.lift (t ≫ j) (𝟙 _) (f := f) (g := w)
    (Category.id_comp _).symm
  have hu : u ≫ i = w ≫ s ≫ j := Limits.pullback.lift_fst _ _ _
  have hx : x ≫ i = t ≫ j := Limits.pullback.lift_fst _ _ _
  have := isFinite_fieldPoint r w
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton q
  have := SmoothOfRelativeDimension.isCurve (k := E) q
  let a := Limits.pullback.fst j i
  let l := Limits.pullback.snd j i
  let u' := Limits.pullback.lift (w ≫ s) u (f := j) (g := i)
    (by rw [Category.assoc, hu])
  let x' := Limits.pullback.lift t x (f := j) (g := i) hx.symm
  have : Nonempty ↥(Limits.pullback j i) := Nonempty.map u' inferInstance
  have := isIntegral_of_isOpenImmersion l
  have : SmoothOfRelativeDimension 1 (l ≫ q) := smoothOfRelativeDimension_comp 0 1 _ _
  have := SmoothOfRelativeDimension.isCurve (k := E) (l ≫ q)
  obtain ⟨L, hk⟩ := h q i (.of_hasPullback _ _) a l (.of_hasPullback _ _)
  obtain ⟨χ, hr, he⟩ := exists_proper_curve_character (l ≫ q) q
    l rfl isAddTorsion_of_finite (m • L.label) hk (z ≫ u)
  obtain ⟨b, hb⟩ := exists_fieldFrobenius (z ≫ u) x
  have hpow (n : ℕ) (hn : ∀ y, n • L.label y = 0) (g) : χ g ^ n = 1 := by
    obtain ⟨y, hy⟩ := hr g
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, ← hy, AddMonoidHom.smul_apply, smul_comm n m, hn, smul_zero, toAdd_one]
  have hap : (D.pull a).HasPoints := SplittingRule.HasPoints.pull hp a
  refine ⟨Y, inferInstance, q, inferInstance, inferInstance, inferInstance, i, u, x,
    Multiplicative L.Values, inferInstance, inferInstance, inferInstance, χ, b,
    .of_hasPullback _ _, Limits.pullback.lift_snd _ _ _, hu, hx,
    comp_eq_one_of_fieldFrobenius u _ χ ?_, hb, ?_, ?_, ?_⟩
  · intro g hg
    have hu' : u' ≫ l = u := Limits.pullback.lift_snd _ _ _
    have hu'' : u' ≫ a = w ≫ s := Limits.pullback.lift_fst _ _ _
    have hv : (D.pull a).splits u' := by rw [SplittingRule.pull_splits, hu'']; exact ht w
    apply Multiplicative.toAdd.injective
    rw [he u' g (by rwa [hu']), AddMonoidHom.smul_apply, (L.value_zero hap u').mp hv, smul_zero]
    rfl
  · intro n
    have hx' : x' ≫ l = x := Limits.pullback.lift_snd _ _ _
    have hx'' : x' ≫ a = t := Limits.pullback.lift_fst _ _ _
    have htest := L.test x' (n * m)
    rw [SplittingRule.after_pull, hx'', mul_smul] at htest
    rw [htest, ← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, he x' b (by rwa [hx']),
      AddMonoidHom.smul_apply, toAdd_one]
  · exact fun n hn => hpow n (L.bound (SplittingRule.Exponent.pull hn a))
  · intro ℓ hℓ hl
    obtain ⟨d, hd⟩ := L.primary_bound hℓ hap (SplittingRule.IsPrimary.pull hl a)
    exact ⟨d, hpow _ hd⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
