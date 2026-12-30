/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibrationImage
public import Nyll.ClassFieldTheory.HigherDimensional.IntegralProjective
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleComponent
import Nyll.SchemeTheory.Morphisms.ProjectivePullback

/-! # The abelian kernel of a smooth projective family over a finite field -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω Λ : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω] [Field Λ]
    [IsSepClosed Λ] {X Y S : Scheme.{u}} [ConnectedSpace Y] [ConnectedSpace S]
    (r : S ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (f : Y ⟶ S) [Smooth f] [GeometricallyConnected f]
    (y : Spec (.of Ω) ⟶ Y) (b : Spec (.of Λ) ⟶ S)

include r in
/-- Apply finiteness over a single closed point of the base. -/
theorem finite_abelian_kernel_projective (hf : IsProjectiveMorphism f) :
    Finite (abelianFundamentalGroupHom y f b).toMonoidHom.ker := by
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨a, _, ha⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := S))
    isClosed_univ.isLocallyClosed
  have : Finite (S.residueField a) := r.finite_residueField_of_closed ⟨a, ha⟩
  let w := S.fromSpecResidueField a
  let q := Limits.pullback.snd f w
  have := isProper_of_isProjectiveMorphism f hf
  have : Smooth q := by unfold q; infer_instance
  have : IsProper q := by unfold q; infer_instance
  have : GeometricallyConnected q := by unfold q; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace q
  have := quasiSeparatedSpace_of_quasiSeparated q
  have := Smooth.geometricallyIntegral_of_geometricallyConnected q
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  apply finite_abelianFundamentalGroupHom_ker_of_fibre (k := S.residueField a) f y b w q _
    (IsPullback.of_hasPullback f w)
  intro L _ _ z
  exact (isClassFieldTheory_integral (k := S.residueField a) q (hf.baseChange w) z).finite_ker

section

variable [IsIntegral X] [IsIntegral Y] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X) (j : Y ⟶ X) [Etale j] [QuasiCompact j]

omit [ConnectedSpace Y] [ConnectedSpace S] [LocallyOfFiniteType r] in
/-- The hypothesis only concerns an étale neighbourhood of the variety.
The base curve and the variety themselves can be nonproper. -/
theorem hasOpenCurve_of_connected_projective_family [SmoothOfRelativeDimension 1 r] [QuasiCompact r]
    (he : f ≫ r = j ≫ p) (hf : IsProjectiveMorphism f) : HasOpenCurve p z := by
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  apply hasOpenCurve_of_finite_kernel p z j r f he
  intro L K _ _ _ _ v a
  exact finite_abelian_kernel_projective r f v a hf

end

section

variable [IsIntegral X] [IsIntegral S]
    (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X) (j : Y ⟶ X) [Etale j]

omit [ConnectedSpace Y] [ConnectedSpace S] [LocallyOfFiniteType r]
    [GeometricallyConnected f] in
/-- One can first restrict to an open of the curve and take a clopen
component after finite étale base change. -/
theorem hasOpenCurve_of_smooth_projective [Nonempty Y]
    [SmoothOfRelativeDimension 1 r] (he : f ≫ r = j ≫ p)
    (hf : IsProjectiveMorphism f) : HasOpenCurve p z := by
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 _
  have := isProper_of_isProjectiveMorphism f hf
  obtain ⟨U, _, ha, B, b, _, _, _, _, C, i, _, _, _, hgi, _⟩ :=
    exists_finiteEtale_geometricallyIntegral_component r f
  let u := b ≫ U.ι
  let g := i ≫ Limits.pullback.snd f u
  let e := i ≫ Limits.pullback.fst f u ≫ j
  have : IsAffine U.toScheme := ha
  have : IsAffine B := isAffine_of_isAffineHom b
  have : Etale u := by unfold u; infer_instance
  have : Etale e := by unfold e; infer_instance
  have : Smooth g := by unfold g; infer_instance
  have : GeometricallyIntegral g := hgi
  have := geometricallyConnected_of_geometricallyIrreducible g
  have : SmoothOfRelativeDimension 1 (u ≫ r) := smoothOfRelativeDimension_comp 0 1 u r
  have hg : IsProjectiveMorphism g := by
    obtain ⟨n, t, _, ht⟩ := hf.baseChange u
    exact ⟨n, i ≫ t, inferInstance, by rw [Category.assoc, ht]⟩
  have := isProper_of_isProjectiveMorphism g hg
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace g
  have := LocallyOfFiniteType.isLocallyNoetherian (e ≫ p)
  have : IsNoetherian C := ⟨⟩
  apply hasOpenCurve_of_connected_projective_family (u ≫ r) g p z e _ hg
  unfold g e
  rw [Category.assoc, ← Category.assoc (Limits.pullback.snd f u), ← Limits.pullback.condition,
    Category.assoc, he, Category.assoc, Category.assoc]

omit [ConnectedSpace Y] [ConnectedSpace S] [LocallyOfFiniteType r] [GeometricallyConnected f]
    [Smooth f] in
/-- The open-image assertion of 2.9 for a generically smooth projective
family. Smoothness is required only over a nonempty part of the base. -/
theorem hasOpenCurve_of_projective_family [SmoothOfRelativeDimension 1 r]
    (he : f ≫ r = j ≫ p) (hf : IsProjectiveMorphism f)
    (U : S.Opens) [Nonempty (f ⁻¹ᵁ U).toScheme] [Smooth (f ∣_ U)] :
    HasOpenCurve p z := by
  have : Nonempty U.toScheme := ⟨(f ∣_ U) (Classical.arbitrary _)⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have : SmoothOfRelativeDimension 1 (U.ι ≫ r) := smoothOfRelativeDimension_comp 0 1 U.ι r
  apply hasOpenCurve_of_smooth_projective (U.ι ≫ r) (f ∣_ U) p z ((f ⁻¹ᵁ U).ι ≫ j)
  · rw [← Category.assoc, morphismRestrict_ι, Category.assoc, he, Category.assoc]
  · exact hf.of_isPullback (isPullback_morphismRestrict f U).flip

end

end HigherDimensionalClassFieldTheory.Wiesend
