/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilImage
public import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
public import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality

/-! # Restriction of a pointed curve fibration to an affine open of the base -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

namespace PointedCurveFibration

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p)

/-- The parameter curve is normal since it is smooth over the ground field. -/
theorem isNormalIntegral : @IsNormalIntegral F.W F.integralBase := by
  have := F.integralBase
  have := F.smoothBase
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 F.toBase
  exact Smooth.isNormalIntegral_of_isIntegral F.toBase

/-- Restrict a pointed curve fibration by pulling it back to a nonempty affine open.
The total space is the pullback in the order `U ×[W] Y`, and both the section
and the map to the original variety are obtained by base change. -/
noncomputable def restrict (U : F.W.Opens) (hU : (U : Set F.W).Nonempty)
    (ha : IsAffineOpen U) : PointedCurveFibration p := by
  have := F.integralBase
  have := F.integral
  have := F.smoothBase
  have := F.geometricBase
  have := F.smooth
  have := F.fibres
  have := F.chart
  have := F.open_source
  have := F.dense_source
  have := F.open_target
  have := F.dominant
  have : Nonempty U.toScheme := by
    obtain ⟨x, hx⟩ := hU
    exact ⟨⟨x, hx⟩⟩
  have : Surjective (U.ι ≫ F.toBase) :=
    ⟨fun _ ↦ ⟨Classical.arbitrary U.toScheme, Subsingleton.elim _ _⟩⟩
  let q := pullback.fst U.ι F.π
  let ε := pullback.snd U.ι F.π
  let σ : U.toScheme ⟶ pullback U.ι F.π := pullback.lift (𝟙 _) (U.ι ≫ F.σ)
    (by rw [Category.id_comp, Category.assoc, F.section_comp, Category.comp_id])
  have : Nonempty ↥(pullback U.ι F.π) := ⟨σ (Classical.arbitrary U.toScheme)⟩
  have : IsIntegral (pullback U.ι F.π) := isIntegral_of_isOpenImmersion ε
  have : IsDominant ε := ⟨ε.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  let e := pullback.snd F.e ε
  have : IsOpenImmersion (e ≫ ε ≫ F.i) := by
    rw [← Category.assoc, show e ≫ ε = pullback.fst F.e ε ≫ F.e from pullback.condition.symm,
      Category.assoc]
    infer_instance
  have : IsDominant e := by
    rw [isDominant_iff, DenseRange, Scheme.Pullback.range_snd]
    exact F.e.denseRange.preimage ε.isOpenEmbedding.isOpenMap
  refine ⟨U.toScheme, ha, isIntegral_of_isOpenImmersion U.ι, U.ι ≫ F.j, inferInstance,
    U.ι ≫ F.toBase, ?_, ?_, GeometricallyIntegral.comp_of_isOpenImmersion U.ι F.toBase,
    pullback U.ι F.π, inferInstance, q, ?_, inferInstance, inferInstance, σ,
    pullback.lift_fst _ _ _, ε ≫ F.i, ?_, ?_, inferInstance,
    pullback F.e ε, e, inferInstance, inferInstance, inferInstance, inferInstance⟩
  · rw [Category.assoc, F.chart_over]
  · exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (U.ι ≫ F.toBase))
  · exact F.projective.of_isPullback (IsPullback.of_hasPullback _ _).flip
  · rw [Category.assoc, F.comm, ← Category.assoc,
      show ε ≫ F.π = q ≫ U.ι from pullback.condition.symm, Category.assoc]
  · exact isClosedImmersion_lift_of_isPullback p F.toBase F.i F.π F.comm F.closed_embedding
      (IsPullback.of_hasPullback U.ι F.π).flip

variable (U : F.W.Opens) (hU : (U : Set F.W).Nonempty) (ha : IsAffineOpen U)

/-- Restriction to a smaller parameter space does not change the values
of the section in the original variety. -/
theorem restrict_section :
    (F.restrict U hU ha).σ ≫ (F.restrict U hU ha).i = U.ι ≫ F.σ ≫ F.i := by
  let σ : U.toScheme ⟶ pullback U.ι F.π := (F.restrict U hU ha).σ
  change σ ≫ pullback.snd U.ι F.π ≫ F.i = U.ι ≫ F.σ ≫ F.i
  have h : σ ≫ pullback.snd U.ι F.π = U.ι ≫ F.σ := pullback.lift_snd _ _ _
  rw [← Category.assoc, h, Category.assoc]

/-- In particular any condition on the image of the section survives restriction. -/
theorem restrict_section_image_subset :
    Set.range ((F.restrict U hU ha).σ ≫ (F.restrict U hU ha).i).base ⊆
      Set.range (F.σ ≫ F.i).base := by
  rw [F.restrict_section]
  rintro _ ⟨x, rfl⟩
  exact ⟨U.ι x, rfl⟩

/-- Opens obtained from the restricted fibration are precisely the opens obtained
from the corresponding parameters of the original fibration. -/
theorem restrict_openImage (V : U.toScheme.Opens) :
    (F.restrict U hU ha).openImage V = F.openImage (U.ι ''ᵁ V) := by
  let q := pullback.fst U.ι F.π
  let ε := pullback.snd U.ι F.π
  let e := pullback.snd F.e ε
  let d := pullback.fst F.e ε
  have he : d ≫ F.e = e ≫ ε := pullback.condition
  have hq : q ≫ U.ι = ε ≫ F.π := pullback.condition
  ext x
  change (∃ z : ↥(pullback F.e ε), q (e z) ∈ V ∧ F.i (ε (e z)) = x) ↔
    ∃ z : F.U, F.π (F.e z) ∈ U.ι ''ᵁ V ∧ F.i (F.e z) = x
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hze : F.e (d z) = ε (e z) :=
      congrArg (fun f : pullback F.e ε ⟶ F.Y ↦ f z) he
    have hzq : U.ι (q (e z)) = F.π (ε (e z)) :=
      congrArg (fun f : pullback U.ι F.π ⟶ F.W ↦ f (e z)) hq
    exact ⟨d z, ⟨q (e z), hz, hzq.trans (congrArg (fun y ↦ F.π y) hze.symm)⟩,
      congrArg (fun y ↦ F.i y) hze⟩
  · rintro ⟨z, ⟨b, hb, hby⟩, rfl⟩
    change U.ι b = F.π (F.e z) at hby
    obtain ⟨y, hyq, hye⟩ := Scheme.Pullback.exists_preimage_pullback b (F.e z) hby
    change q y = b at hyq
    change ε y = F.e z at hye
    obtain ⟨u, -, hue⟩ := Scheme.Pullback.exists_preimage_pullback z y hye.symm
    change e u = y at hue
    refine ⟨u, ?_, ?_⟩
    · rwa [hue, hyq]
    · rw [hue, hye]

end PointedCurveFibration

end AlgebraicGeometry
