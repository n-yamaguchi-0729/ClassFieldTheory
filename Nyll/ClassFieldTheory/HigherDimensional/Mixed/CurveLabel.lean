/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AbelianDatum
public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryBound
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveRestriction

/-! # Abelian labels on a single test curve

A covering datum records kernels. A label is chosen separately on each
test curve. No identifications of the finite groups on different curves
are required. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open ProCGroups.ProC.OpenNormalSubgroup

variable {Y X : Scheme.{u}} {k : Type u} [Field k] [Finite k] [IsIntegral Y]
    (c : Y ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

/-- Labels on idèle classes detecting the exact splitting order of each point. -/
structure CurveLabel (D : SplittingRule Y) where
  /-- The finite abelian group of labels. -/
  Values : Type (u + 1)
  /-- Addition of labels. -/
  [group : AddCommGroup Values]
  /-- Finiteness of the label group. -/
  [finite : Finite Values]
  /-- The character on the full group of curve classes. -/
  label : CurveClasses c →+ Values
  /-- Continuity for the discrete topology on the labels. -/
  continuous : @Continuous _ _ _ ⊥ label
  /-- Evaluation on all residue extensions agrees with the datum. -/
  test : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y) (n : ℕ),
    D.After n x ↔ n • label (curveEquiv c (Wiesend.fieldClass c x)) = 0

attribute [instance] CurveLabel.group CurveLabel.finite

namespace CurveLabel

variable {D : SplittingRule Y} {c} (L : CurveLabel c D)

instance : TopologicalSpace L.Values := ⊥
instance : DiscreteTopology L.Values := ⟨rfl⟩

omit [IsIntegral Y] in
theorem value_zero (hp : D.HasPoints) {F : Type u} [Field F] [Finite F]
    (x : Spec (.of F) ⟶ Y) :
    D.splits x ↔ L.label (curveEquiv c (Wiesend.fieldClass c x)) = 0 := by
  rw [← hp.one_iff, L.test, one_smul]

omit [IsIntegral Y] in
theorem bound {n : ℕ} (hn : D.Exponent n) (a : CurveClasses c) : n • L.label a = 0 := by
  let φ := L.label.comp (curveEquiv c).toAddEquiv.toAddMonoidHom
  have hφ : Continuous φ := L.continuous.comp (curveEquiv c).continuous
  have h : n • φ = 0 := by
    refine Wiesend.continuous_hom_ext c (hφ.const_smul _) continuous_const ?_
    intro x
    have := c.finite_residueField_of_closed x
    rw [← Wiesend.fieldClass_fromSpecResidueField, AddMonoidHom.smul_apply]
    exact (L.test _ n).mp (hn _)
  obtain ⟨b, rfl⟩ := (curveEquiv c).surjective a
  exact DFunLike.congr_fun h b

variable (c)

/-- The finite abelian quotient of the curve itself supplies a label
through its Artin map. -/
theorem of_fits {Ω : Type u} [Field Ω] [IsSepClosed Ω] {z : Spec (.of Ω) ⟶ Y}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : D.Fits N)
    (ha : IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup)) :
    ∃ L : CurveLabel c D, ∀ a : CurveClasses c, ∀ g : π₁ᵉᵗ(z),
      TopologicalAbelianization.mk _ g = (curveArtin c z a).toMul →
        (L.label a = 0 ↔ g ∈ N) := by
  let Q := π₁ᵉᵗ(z) ⧸ N.toSubgroup
  let : CommGroup Q := { mul_comm := ha.is_comm.comm }
  let f := TopologicalAbelianization.lift (quotientProj N)
  let φ : CurveClasses c →+ Additive Q :=
    f.toMonoidHom.toAdditive.comp (curveArtin c z)
  have hc : @Continuous _ _ _ ⊥ φ := by
    have hv : Continuous φ := f.continuous.comp (continuous_curveArtin c z)
    exact (show (inferInstance : TopologicalSpace (Additive Q)) = ⊥ from
      DiscreteTopology.eq_bot (α := Additive Q)) ▸ hv
  have ht {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ Y) (n : ℕ) :
      D.After n x ↔ n • φ (curveEquiv c (Wiesend.fieldClass c x)) = 0 := by
    obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
    rw [h.after_iff x hg, AddMonoidHom.comp_apply, curveEquiv_reciprocity,
      Wiesend.reciprocity_fieldClass, ← hg.abelian]
    change g ^ n ∈ N ↔ n • Additive.ofMul (f (TopologicalAbelianization.mk _ g)) = 0
    rw [← ofMul_pow, ← map_pow, ← map_pow]
    exact quotientProj_eq_one_iff.symm
  refine ⟨⟨Additive Q, φ, hc, fun x n => ht x n⟩, ?_⟩
  intro a g hg
  change f (curveArtin c z a).toMul = 1 ↔ _
  rw [← hg]
  exact quotientProj_eq_one_iff

end CurveLabel

variable {p : X ⟶ Spec (.of (ULift.{u} ℤ))} [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] {D : SplittingRule X}

theorem AbelianDatum.vertical_label (h : AbelianDatum p D)
    (i : Y ⟶ X) [LocallyOfFiniteType i] [QuasiCompact i] : Nonempty (CurveLabel c (D.pull i)) := by
  have := Smooth.isNormalIntegral_of_isIntegral c
  have := IsNormalIntegral.isNormal Y
  have : IsSeparated (i ≫ p) := by
    rw [specULiftZIsTerminal.hom_ext (i ≫ p) (c ≫ specULiftZIsTerminal.from _)]
    infer_instance
  let m := (exists_curveModel (i ≫ p) (IsCurve.topologicalKrullDim_eq_one (f := c))).some
  let y := Y.genericExtensionMorphism (SeparableClosure Y.functionField)
  obtain ⟨_, hn, ha⟩ := h.abelian_test m i y
  exact ⟨(CurveLabel.of_fits c hn ha).choose⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
