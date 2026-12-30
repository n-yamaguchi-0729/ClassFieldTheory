/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeAbelianMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibrationImage

/-! # Closing up the horizontal test supplied by a smooth neighbourhood -/

public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

open ProCGroups.Abelian

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y R : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [TotallyDisconnectedSpace B]
    (F : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* B)

local notation "π" => abelianFundamentalGroupHom

include p in
omit [QuasiCompact p] [IsSeparated p] in
/-- The relative criterion on a smooth étale neighbourhood works
with any quotient of the ambient group satisfying the vertical test. -/
theorem openCurve_in_etale [IsNormal X]
    (q : Y ⟶ Spec (.of k)) [Smooth q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [Etale i] [QuasiCompact i] (y : Spec (.of L) ⟶ Y)
    (g : Y ⟶ R) (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = q) (hs : ∃ V : Y.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g))
    (ho : IsOpen (Set.range F)) (hF : VerticalTarget q y g (F.comp (π y i z))) :
    HasOpenRelativeCurve q y g (F.comp (π y i z)) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  apply (relative_criterion q y g _ hF d hg hs).curve y
  rw [abelianFundamentalGroupHom_id]
  exact isOpen_range_comp (π y i z) F (isOpen_abelian_range_etale y z i) ho

omit [Finite k] [TotallyDisconnectedSpace B] [CompactSpace B] [T2Space B] in
/-- Passing to the normalization of the image preserves openness,
since the original image factors through it. -/
theorem exists_open_normalized_image
    (q : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 q] [IsSeparated q] [QuasiCompact q]
    (i : Y ⟶ X) [LocallyQuasiFinite i] (hi : i ≫ p = q)
    (y : Spec (.of L) ⟶ Y) (ho : IsOpen (Set.range (F.comp (π y i z)))) :
    ∃ (C : ClosedCurve p) (b : Y ⟶ C.normalized), b ≫ C.inclusion = i ∧
      IsOpen (Set.range (F.comp (π (y ≫ b) C.inclusion z))) := by
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := Smooth.isNormalIntegral_of_isIntegral q
  have := IsNormalIntegral.isNormal Y
  have hd : topologicalKrullDim Y = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1
  have : LocallyOfFiniteType (i ≫ p) := by rw [hi]; infer_instance
  have := locallyOfFiniteType_of_comp i p
  have : QuasiCompact (i ≫ p) := by rw [hi]; infer_instance
  have := QuasiCompact.of_comp i p
  obtain ⟨C, b, hb⟩ := exists_normalized_closure p i hd
  refine ⟨C, b, hb, ?_⟩
  rw [← hb, ← abelianFundamentalGroupHom_comp y b (y ≫ b) C.inclusion z] at ho
  apply Subgroup.isOpen_mono (H₂ := (F.comp (π (y ≫ b) C.inclusion z)).toMonoidHom.range)
    (H₁ := (F.comp ((π (y ≫ b) C.inclusion z).comp (π y b (y ≫ b)))).toMonoidHom.range) _ ho
  rintro _ ⟨a, rfl⟩
  exact ⟨π y b (y ≫ b) a, rfl⟩

omit [Finite k] in
theorem not_subsingleton_range_of_curve (q : Y ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 q] (b : Y ⟶ R) [LocallyQuasiFinite b] :
    ¬ (Set.range b).Subsingleton := by
  intro h
  have he : b ⁻¹' {b (genericPoint Y)} = Set.univ :=
    Set.eq_univ_of_forall fun x => h (Set.mem_range_self x) (Set.mem_range_self _)
  have : DiscreteTopology Y :=
    isDiscrete_univ_iff.mp (he ▸ b.isDiscrete_preimage_singleton _)
  have hd : topologicalKrullDim Y = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1
  have := topologicalKrullDim_zero_of_discreteTopology Y
  rw [hd] at this
  exact not_le_of_gt zero_lt_one this

end HigherDimensionalClassFieldTheory.Wiesend
