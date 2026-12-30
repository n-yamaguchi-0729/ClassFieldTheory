/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Inertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.StrictLocalModel
public import Nyll.SchemeTheory.Morphisms.SmoothInCodimensionOne
public import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

/-! # Specializing a deck transformation at a generic boundary point -/

public section

universe u

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
    (D : X.EffectiveCartierDivisor) (W : FiniteEtale D.val.supportComplement)

/-- On the complement of the boundary the normalization gives back the original cover. -/
theorem normalization_square :
    IsPullback (W.hom ≫ D.val.supportComplement.ι).toNormalization W.hom
      (W.hom ≫ D.val.supportComplement.ι).fromNormalization D.val.supportComplement.ι := by
  let g : W.left ⟶ D.val.supportComplement := W.hom
  let j := D.val.supportComplement.ι
  have : IsFiniteEtale g := W.prop
  have sq : IsPullback (𝟙 W.left) g (g ≫ j) j :=
    IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  have r := isPullback_normalizationMap_of_smooth (g ≫ j) j sq
  have e : IsPullback g.toNormalization g g.fromNormalization (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by
        simp only [Scheme.Hom.toNormalization_fromNormalization, Category.comp_id]⟩
  have h := e.paste_horiz r
  rw [Scheme.Hom.toNormalization_normalizationMap, Category.id_comp, Category.id_comp] at h
  exact h

/-- Extending deck transformations respects every nonnegative power. -/
theorem normalizationDeck_pow (σ : Aut W) (n : ℕ) :
    (End.of (normalizationDeck D W σ) ^ n).asHom = normalizationDeck D W (σ ^ n) := by
  let f := W.hom ≫ D.val.supportComplement.ι
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_
      (Category.id_comp _) (Scheme.Hom.normalizationDesc_comp _ _ _ _)
    rw [normalizationDeck, Scheme.Hom.toNormalization_normalizationDesc]
    change f.toNormalization ≫ 𝟙 _ = 𝟙 _ ≫ f.toNormalization
    rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, ih]
    refine Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization ?_ ?_
      (Scheme.Hom.normalizationDesc_comp _ _ _ _)
    · simp only [f, normalizationDeck, Scheme.Hom.toNormalization_normalizationDesc,
        Scheme.Hom.toNormalization_normalizationDesc_assoc, Aut.mul_asIso, Category.assoc]
      rfl
    · simp only [f, normalizationDeck, Category.assoc, Scheme.Hom.normalizationDesc_comp]

/-- The action on the normalization has period dividing the order of the deck group element. -/
theorem normalizationDeck_period (σ : Aut W) (n : ℕ) (h : σ ^ n = 1) :
    End.of (normalizationDeck D W σ) ^ n = 1 := by
  apply End.ext
  rw [normalizationDeck_pow, h, ← pow_zero σ, ← normalizationDeck_pow, pow_zero]

variable {k : Type u} [Field k] [PerfectField k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]

omit [PerfectField k] in
include p in
/-- Finiteness of the normalization in a finite étale cover of the open. -/
theorem finite_boundary_normalization [IsReduced W.left] :
    IsFinite (W.hom ≫ D.val.supportComplement.ι).fromNormalization :=
  isFinite_fromNormalization_of_locallyOfFiniteType (X := W.left) _
    (isNagataScheme_of_locallyOfFiniteType_over_field k p)

omit [IsLocallyNoetherian X] in
private theorem componentGeometricPoint_apply (E : Component D)
    (a : Spec (.of (AlgebraicClosure (X.residueField (componentPoint D E))))) :
    componentGeometricPoint D E a = componentPoint D E := by
  let x := componentPoint D E
  let i := Spec.map (CommRingCat.ofHom
    (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x))))
  exact Scheme.fromSpecResidueField_apply (X := X) x (i a)

/-- Above the generic point of a boundary component the normalized
cover is regular, without a condition on the residue characteristic. -/
theorem regular_boundary_normalization [IsNormal W.left]
    [IsFinite (W.hom ≫ D.val.supportComplement.ι).fromNormalization]
    (hreg : D.IsAmbientRegularAlongSupport) (E : Component D)
    (z : Spec (.of (AlgebraicClosure (X.residueField (componentPoint D E)))) ⟶
      (W.hom ≫ D.val.supportComplement.ι).normalization)
    (hz : z ≫ (W.hom ≫ D.val.supportComplement.ι).fromNormalization =
      componentGeometricPoint D E) :
    Set.range z ⊆ regularLocus (W.hom ≫ D.val.supportComplement.ι).normalization := by
  let f := W.hom ≫ D.val.supportComplement.ι
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsNormal f.normalization := isNormal_normalization (X := W.left) f fun V hV => by
    have : IsNoetherian V :=
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp hV }
    exact finite_irreducibleComponents_of_isNoetherian
  have : IsLocallyNoetherian f.normalization :=
    LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization
  let a := IsLocalRing.closedPoint (AlgebraicClosure (X.residueField (componentPoint D E)))
  have hy : f.fromNormalization (z a) = componentPoint D E := by
    change (z ≫ (W.hom ≫ D.val.supportComplement.ι).fromNormalization) a = _
    rw [hz]
    exact componentGeometricPoint_apply D E a
  have hd : ringKrullDim (X.presheaf.stalk (f.fromNormalization (z a))) = 1 := by
    rw [hy]
    have := isDomain_stalk_componentPoint D hreg E
    have := isDiscreteValuationRing_stalk_componentPoint D hreg E
    exact IsDiscreteValuationRing.ringKrullDim_eq_one _
  have h := regular_stalk_of_dim_one f.fromNormalization (z a) hd
  exact Set.range_subset_iff.mpr fun b ↦ (Subsingleton.elim a b) ▸ h

/-- Points above the generic points of the boundary admit smooth neighborhoods. -/
theorem smooth_boundary_normalization [IsNormal W.left]
    (hreg : D.IsAmbientRegularAlongSupport) (E : Component D)
    (z : Spec (.of (AlgebraicClosure (X.residueField (componentPoint D E)))) ⟶
      (W.hom ≫ D.val.supportComplement.ι).normalization)
    (hz : z ≫ (W.hom ≫ D.val.supportComplement.ι).fromNormalization =
      componentGeometricPoint D E) :
    ∃ O : (W.hom ≫ D.val.supportComplement.ι).normalization.Opens, Set.range z ⊆ O ∧
      Smooth (O.ι ≫ (W.hom ≫ D.val.supportComplement.ι).fromNormalization ≫ p) := by
  let f := W.hom ≫ D.val.supportComplement.ι
  have : IsFinite f.fromNormalization := finite_boundary_normalization D W p
  let a := IsLocalRing.closedPoint (AlgebraicClosure (X.residueField (componentPoint D E)))
  have hr := regular_boundary_normalization D W hreg E z hz (Set.mem_range_self a)
  let q := f.fromNormalization ≫ p
  obtain ⟨U, hy, hU⟩ := (smoothAt_iff_isRegularLocalRing_stalk q (z a) (by infer_instance)).mpr hr
  refine ⟨U, Set.range_subset_iff.mpr fun b ↦ (Subsingleton.elim a b) ▸ hy, ?_⟩
  rw [← q.resLE_comp_ι (U := ⊤) le_top]
  infer_instance

end EtaleFundamentalGroups.CartierBoundary
