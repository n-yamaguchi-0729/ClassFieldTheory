/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveFamilyKernel
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FrobeniusPower
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Simultaneous tests for interpolation and openness of the abelian image -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X) (i : Y ⟶ X)

local notation "T" => AddCircle (1 : ℚ)

/-- Two assertions about a test morphism into the given variety. During
induction the test can fail to be dominant. The open image condition
is therefore only used as an implication. -/
structure TestCriterion : Prop where
  /-- Every primary character has a continuous interpolant on the test. -/
  primary : ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : Classes p →+ T,
    IsPrimaryCharacter ℓ χ → @Continuous (Classes p) T _ ⊥ χ →
    let _ : TopologicalSpace T := ⊥
    Interpolates p χ i
  /-- An open image on the test yields an open image on a normalized curve. -/
  curve : ∀ {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ Y),
    IsOpen (Set.range (abelianFundamentalGroupHom y i z)) → HasOpenCurve p z

variable {p z i}

namespace TestCriterion

omit [QuasiCompact p] in
theorem comp (h : TestCriterion p z i) (a : S ⟶ Y) : TestCriterion p z (a ≫ i) := by
  constructor
  · intro ℓ hℓ χ hp hc
    let : TopologicalSpace T := ⊥
    exact (h.primary ℓ hℓ χ hp hc).comp a
  · intro L _ _ b ho
    let y := Y.algClosedPointHom (Classical.arbitrary Y)
    exact h.curve y (isOpen_abelian_range_of_comp y b z a i ho)

theorem of_etale (q : Y ⟶ Spec (.of k)) [Smooth q] [IsSeparated q] [QuasiCompact q]
    (hi : i ≫ p = q) (e : S ⟶ Y) [Etale e] [QuasiCompact e]
    (h : TestCriterion p z (e ≫ i)) : TestCriterion p z i := by
  constructor
  · intro ℓ hℓ χ hp hc
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    have : LocallyOfFiniteType (i ≫ p) := hi.symm ▸ inferInstanceAs (LocallyOfFiniteType q)
    have := LocallyOfFiniteType.of_comp this
    exact interpolates_of_etale_test p isAddTorsion_rationalCircle χ hc q i hi e
      (h.primary ℓ hℓ χ hp hc)
  · intro L _ _ y ho
    have := Smooth.isNormalIntegral_of_isIntegral q
    have := LocallyOfFiniteType.isLocallyNoetherian q
    have := QuasiCompact.compactSpace_of_compactSpace q
    have : IsNoetherian Y := ⟨⟩
    let b := S.algClosedPointHom (Classical.arbitrary S)
    exact h.curve b (isOpen_abelian_range_comp y b z e i (isOpen_abelian_range_etale b y e) ho)

omit [QuasiCompact p] in
theorem of_frobeniusPower [Fintype k] (q : Y ⟶ Spec (.of k)) [Smooth q] [IsSeparated q]
    {n : ℕ} (h : TestCriterion p z (q.frobeniusPower n ≫ i)) : TestCriterion p z i := by
  constructor
  · intro ℓ hℓ χ hp hc
    let : TopologicalSpace T := ⊥
    exact Interpolates.of_frobeniusPower p q i (h.primary ℓ hℓ χ hp hc)
  · intro L _ _ y ho
    apply h.curve y
    apply isOpen_abelian_range_comp y y z _ _ _ ho
    rw [Set.range_eq_univ.mpr (fun g => ⟨g, abelian_frobeniusPower q y n g⟩)]
    exact isOpen_univ

theorem of_section (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (s : S ⟶ Y) (hs : s ≫ f = 𝟙 _) (hi : i ≫ p = f ≫ r)
    (h : TestCriterion p z (s ≫ i)) : TestCriterion p z i := by
  constructor
  · intro ℓ hℓ χ hp hc
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
    have := LocallyOfFiniteType.of_comp this
    exact interpolates_family_test p isAddTorsion_rationalCircle χ hc r hℓ hp f s hs i hi
      (h.primary ℓ hℓ χ hp hc)
  · intro L _ _ y ho
    let b := S.algClosedPointHom (Classical.arbitrary S)
    apply h.curve b
    apply isOpen_abelian_range_comp y b z s i _ ho
    apply isOpen_abelian_range_of_finite_ker y b b s f (finite_abelian_kernel_curve_family r f y b)
    rw [hs, abelianFundamentalGroupHom_id]
    change IsOpen (Set.range (id : TopologicalAbelianization π₁ᵉᵗ(b) → _))
    rw [Set.range_id]
    exact isOpen_univ

omit [QuasiCompact p] in
theorem criteria (h : TestCriterion p z (𝟙 X)) : HasOpenCurve p z ∧ PrimaryTrivial p := by
  constructor
  · apply h.curve z
    rw [abelianFundamentalGroupHom_id]
    change IsOpen (Set.range (id : TopologicalAbelianization π₁ᵉᵗ(z) → _))
    rw [Set.range_id]
    exact isOpen_univ
  · intro ℓ hℓ χ hp hc
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    exact Interpolates.etaleTrivial p (h.primary ℓ hℓ χ hp hc)

end TestCriterion

variable (p z i)

/-- The base case uses the normalized closure of the image. -/
theorem testCriterion_curve (q : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q]
    [IsSeparated q] [QuasiCompact q] [LocallyQuasiFinite i] (hi : i ≫ p = q) :
    TestCriterion p z i := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := LocallyOfFiniteType.of_comp this
  constructor
  · intro _ _ χ _ hc
    let : TopologicalSpace T := ⊥
    have : DiscreteTopology T := ⟨rfl⟩
    exact interpolates_curve_test p isAddTorsion_rationalCircle χ hc q i hi
  · intro L _ _ y ho
    have := Smooth.isNormalIntegral_of_isIntegral q
    have := IsNormalIntegral.isNormal Y
    have hd : topologicalKrullDim Y = 1 := by
      simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1
    have := QuasiCompact.compactSpace_of_compactSpace q
    have := LocallyOfFiniteType.isLocallyNoetherian q
    have : IsNoetherian Y := ⟨⟩
    obtain ⟨C, a, ha⟩ := exists_normalized_closure p i hd
    refine ⟨C, _, inferInstance, inferInstance, y ≫ a, ?_⟩
    apply isOpen_abelian_range_of_comp (y ≫ a) y z a C.inclusion
    rwa [ha]

end HigherDimensionalClassFieldTheory.Wiesend
