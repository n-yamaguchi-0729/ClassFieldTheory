/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataSectionBound

/-! # Unramified labels on the curves in fibres -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X S V B A : Scheme.{u}} {D : SplittingRule X}

/-- The label on every smooth curve in a fibre factors through the
class group of its smooth proper model. The constant field may vary. -/
def UnramifiedFibres (D : SplittingRule X) (f : X ⟶ S) : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ X) [LocallyOfFiniteType i], (Set.range (i ≫ f)).Subsingleton →
      ∃ L : CurveLabel c (D.pull i), curveUnits c ≤ L.label.ker

theorem UnramifiedFibres.pull {f : X ⟶ S} (h : UnramifiedFibres D f)
    (a : V ⟶ X) [LocallyOfFiniteType a] (g : V ⟶ B) (b : B ⟶ S)
    (he : a ≫ f = g ≫ b) : UnramifiedFibres (D.pull a) g := by
  intro k _ _ C c _ _ i _ hs
  rw [SplittingRule.pull_comp]
  apply h
  rw [Category.assoc, he, ← Category.assoc]
  change (Set.range (b ∘ (i ≫ g))).Subsingleton
  rw [Set.range_comp]
  exact hs.image _

theorem UnramifiedFibres.fibre {P : SplittingRule A} {f : X ⟶ S} {j : A ⟶ X}
    (h : UnramifiedFibres P (j ≫ f)) {E : Type u} [Field E] [Finite E]
    (w : Spec (.of E) ⟶ S) : FibreLabel f j P w 1 := by
  intro Y V q i sq a _ l _ sl _ _
  simp only [one_smul]
  apply h
  rw [(sl.paste_vert sq).w]
  change (Set.range (w ∘ (l ≫ q))).Subsingleton
  rw [Set.range_comp]
  exact Set.Subsingleton.image Set.subsingleton_of_subsingleton _

variable [IsIntegral A] [IsIntegral S]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {P : SplittingRule A} {ℓ : ℕ}

include hs in
theorem AbelianDatum.of_primary_unramified (h : AbelianDatum (j ≫ f ≫ r) P)
    (hS : IsRegular S) (hℓ : ℓ.Prime) (hp : P.IsPrimary ℓ) (ht : (P.pull s).Realizable)
    (hu : UnramifiedFibres P (j ≫ f)) : P.Realizable := by
  obtain ⟨n, hn⟩ := h.bound_of_section r f j s hs hS hℓ hp ht (Or.inr hu.fibre)
  have : NeZero (ℓ ^ n) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
  exact h.toIsCoveringDatum.of_unramified_family r f j s hs hS hn hu.fibre ht

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
