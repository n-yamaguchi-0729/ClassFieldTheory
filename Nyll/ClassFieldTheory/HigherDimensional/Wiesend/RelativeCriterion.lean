/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalSection
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalImage
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FrobeniusPower
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Simultaneous relative tests for a horizontal curve and characteristic-primary characters -/

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y Z A S : Scheme.{u}} [IsIntegral X] [IsIntegral A] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X) (g : X ⟶ Z)
    {B : Type v} [CommGroup B] [TopologicalSpace B]
    (F : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* B) (i : A ⟶ X)

local notation "T" => AddCircle (1 : ℚ)
local notation "π" => abelianFundamentalGroupHom

/-- A smooth test curve, quasi-finite over the given base, whose
abelian fundamental group has open image in the target. -/
def HasOpenRelativeCurve : Prop :=
  ∃ (C : Scheme.{u}) (_ : IsIntegral C) (q : C ⟶ Spec (.of k)) (a : C ⟶ X),
    SmoothOfRelativeDimension 1 q ∧ IsSeparated q ∧ QuasiCompact q ∧
    a ≫ p = q ∧ LocallyQuasiFinite (a ≫ g) ∧
      ∃ (L : Type u) (_ : Field L) (_ : IsSepClosed L) (y : Spec (.of L) ⟶ C),
        IsOpen (Set.range (F.comp (π y a z)))

/-- The two induction hypotheses for the relative theorem. The map to
the ambient variety can have arbitrary image. -/
structure RelativeCriterion : Prop where
  /-- Interpolation over the test scheme. -/
  primary : ∀ χ : Classes p →+ T,
    IsPrimaryCharacter (ringChar k) χ → @Continuous (Classes p) T _ ⊥ χ →
    VerticalUnits p χ g → let _ : TopologicalSpace T := ⊥
                          Interpolates p χ i
  /-- Descent of the open image to a horizontal test curve. -/
  curve : ∀ {L : Type u} [Field L] [IsSepClosed L] (a : Spec (.of L) ⟶ A),
    IsOpen (Set.range (F.comp (π a i z))) → HasOpenRelativeCurve p z g F

variable {p z g F i} [IsTopologicalGroup B] [CompactSpace B] [T2Space B]

namespace RelativeCriterion

omit [CompactSpace B] [T2Space B] in
theorem comp (h : RelativeCriterion p z g F i) (b : S ⟶ A) :
    RelativeCriterion p z g F (b ≫ i) := by
  constructor
  · intro χ hp hc hu
    let : TopologicalSpace T := ⊥
    exact (h.primary χ hp hc hu).comp b
  · intro L _ _ y ho
    let a := A.algClosedPointHom (Classical.arbitrary A)
    apply h.curve a
    rw [← abelianFundamentalGroupHom_comp y b a i z] at ho
    exact Subgroup.isOpen_mono (H₁ := (F.comp ((π a i z).comp (π y b a))).toMonoidHom.range)
      (H₂ := (F.comp (π a i z)).toMonoidHom.range)
      (by rintro _ ⟨c, rfl⟩; exact ⟨π y b a c, rfl⟩) ho

theorem of_etale (q : A ⟶ Spec (.of k)) [Smooth q] [IsSeparated q] [QuasiCompact q]
    (hi : i ≫ p = q) (e : S ⟶ A) [Etale e] [QuasiCompact e]
    (h : RelativeCriterion p z g F (e ≫ i)) : RelativeCriterion p z g F i := by
  constructor
  · intro χ hp hc hu
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    exact interpolates_of_etale_test p isAddTorsion_rationalCircle χ hc q i hi e
      (h.primary χ hp hc hu)
  · intro L _ _ a ho
    have := Smooth.isNormalIntegral_of_isIntegral q
    have := LocallyOfFiniteType.isLocallyNoetherian q
    let b := S.algClosedPointHom (Classical.arbitrary S)
    apply h.curve b
    rw [← abelianFundamentalGroupHom_comp b e a i z]
    exact isOpen_range_comp (π b e a) (F.comp (π a i z)) (isOpen_abelian_range_etale b a e) ho

theorem of_frobeniusPower [Fintype k] (q : A ⟶ Spec (.of k)) [Smooth q] [IsSeparated q]
    {n : ℕ} (h : RelativeCriterion p z g F (q.frobeniusPower n ≫ i)) :
    RelativeCriterion p z g F i := by
  constructor
  · intro χ hp hc hu
    let : TopologicalSpace T := ⊥
    exact Interpolates.of_frobeniusPower p q i (h.primary χ hp hc hu)
  · intro L _ _ a ho
    apply h.curve a
    rw [← abelianFundamentalGroupHom_comp a _ a i z]
    apply isOpen_range_comp (π a (q.frobeniusPower n) a) (F.comp (π a i z)) _ ho
    rw [Set.range_eq_univ.mpr (fun x => ⟨x, abelian_frobeniusPower q a n x⟩)]
    exact isOpen_univ

theorem of_section [TotallyDisconnectedSpace B] (hF : VerticalTarget p z g F)
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    (hi : i ≫ p = j ≫ f ≫ r) (b : S ⟶ Z) (hb : i ≫ g = (j ≫ f) ≫ b)
    (h : RelativeCriterion p z g F (s ≫ i)) : RelativeCriterion p z g F i := by
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  constructor
  · intro χ hp hc hu
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    exact interpolates_of_vertical_section r f j s hs isAddTorsion_rationalCircle
      p g i hi b hb χ hc hu (CharP.prime_ringChar k) hp (h.primary χ hp hc hu)
  · intro L _ _ a ho
    let y := S.algClosedPointHom (Classical.arbitrary S)
    have hh := hF.comp p z g F (j ≫ f ≫ r) i hi a (j ≫ f) b hb
    apply h.curve y
    rw [← abelianFundamentalGroupHom_comp y s a i z]
    exact isOpen_vertical_section r f j s hs a y (F.comp (π a i z)) ho hh

omit [IsTopologicalGroup B] [CompactSpace B] [T2Space B] in
theorem of_curve (q : A ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsSeparated q] [QuasiCompact q] (hi : i ≫ p = q) (hg : LocallyQuasiFinite (i ≫ g)) :
    RelativeCriterion p z g F i := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  constructor
  · intro χ _ hc _
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    exact interpolates_curve_test p isAddTorsion_rationalCircle χ hc q i hi
  · intro L _ _ a ho
    exact ⟨A, inferInstance, q, i, inferInstance, inferInstance, inferInstance, hi, hg,
      L, inferInstance, inferInstance, a, ho⟩

end RelativeCriterion

end HigherDimensionalClassFieldTheory.Wiesend
