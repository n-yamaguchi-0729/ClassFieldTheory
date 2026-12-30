/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibration
public import Nyll.SchemeTheory.Morphisms.SmoothCurveSpreading
import Nyll.SchemeTheory.FunctionFields.GeometricIntegrality
import Mathlib.AlgebraicGeometry.AffineSpace
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IrreducibleOfDominant

/-! # Spreading a one-parameter pencil to a pointed fibration -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace PointedCurveFibration

/-- A one-parameter projective pencil with a section gives a pointed
curve fibration near a smooth connected member meeting the common open. -/
theorem of_affineLine [IsIntegral X] (p : X ⟶ Spec (.of k))
    {Y : Scheme.{u}} (π : Y ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k)))
    (hp : IsProjectiveMorphism π) [LocallyOfFinitePresentation π]
    (σ : 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ⟶ Y) (hσ : σ ≫ π = 𝟙 _)
    (i : Y ⟶ X) (hi : i ≫ p = π ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)))
    (hclosed : IsClosedImmersion (pullback.lift i π hi))
    (a₀ : Spec (.of k) ⟶ X)
    (ha₀ : σ ≫ i = (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k)) ≫ a₀)
    {V : Scheme.{u}} (j : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion (j ≫ i)]
    (s : 𝔸(ULift.{u} (Fin 1); Spec (.of k)))
    (hc : _root_.IsPreconnected (π.base ⁻¹' {s})) (hm : ∃ v : V, π (j v) = s)
    (hs : ∀ y : Y, π y = s → y ∈ π.smoothLocus ∧
      topologicalKrullDimAt (π.fiber (π y)) (π.asFiber y) = ((1 : ℕ) : WithBot ℕ∞)) :
    ∃ F : PointedCurveFibration p, F.σ ≫ F.i = F.toBase ≫ a₀ ∧
      ∀ x : V, π (j x) = genericPoint (𝔸(ULift.{u} (Fin 1); Spec (.of k))) →
        ∃ z : F.U, F.i (F.e z) = i (j x) ∧
          ∀ O : F.W.Opens, O.carrier.Nonempty → F.π (F.e z) ∈ O := by
  let T := 𝔸(ULift.{u} (Fin 1); Spec (.of k))
  let τ : T ⟶ Spec (.of k) := T ↘ Spec (.of k)
  have : SmoothOfRelativeDimension 1 τ := AffineSpace.smoothOfRelativeDimension_fin 1
  have : Smooth τ := SmoothOfRelativeDimension.smooth 1 τ
  have : IsNormalIntegral T := Smooth.isNormalIntegral_of_isIntegral τ
  have : IsNormal T := IsNormalIntegral.isNormal T
  obtain ⟨W, hW, hsW, hY, hq, hgi, σ', hσ', hσi⟩ :=
    exists_smooth_geometricallyIntegral_neighbourhood τ π hp σ hσ s hc 1 hs
  have : Nonempty W := ⟨⟨s, hsW⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : Surjective (W.ι ≫ τ) := ⟨Function.surjective_to_subsingleton _⟩
  have hbase := GeometricallyIntegral.comp_of_isOpenImmersion W.ι τ
  let a := projectiveSpaceOver.affineChart 1 0
    (Equiv.ulift.{u}.trans (finSuccAboveEquiv (0 : Fin (1 + 1)))) (Spec (.of k))
  let ε := pullback.fst π W.ι
  let q := pullback.snd π W.ι
  let e := pullback.snd j ε
  have : Nonempty ↥(pullback j ε) := by
    obtain ⟨v, hv⟩ := hm
    obtain ⟨y, hy⟩ : j v ∈ Set.range ε.base := by
      rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι, Set.mem_preimage, hv]
      exact hsW
    obtain ⟨u, -, -⟩ := Scheme.Pullback.exists_preimage_pullback v y hy.symm
    exact ⟨u⟩
  have : IsOpenImmersion (e ≫ ε ≫ i) := by
    rw [← Category.assoc, show e ≫ ε = pullback.fst j ε ≫ j from pullback.condition.symm,
      Category.assoc]
    infer_instance
  have : IsDominant (e ≫ ε ≫ i) :=
    ⟨(e ≫ ε ≫ i).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  refine ⟨⟨W.toScheme, hW, inferInstance, W.ι ≫ a, inferInstance, W.ι ≫ τ, ?_, ?_, hbase,
    pullback π W.ι, hY, q, hp.baseChange W.ι, hq, hgi, σ', hσ', ε ≫ i, ?_,
    isClosedImmersion_lift_baseChange p τ i π hi hclosed W.ι,
    IsDominant.of_comp e (ε ≫ i), pullback j ε, e, inferInstance,
    ⟨e.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩, inferInstance,
    inferInstance⟩, ?_, ?_⟩
  · rw [Category.assoc, projectiveSpaceOver.affineChart_over]
  · exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (W.ι ≫ τ))
  · rw [Category.assoc, hi, ← Category.assoc,
      show ε ≫ π = q ≫ W.ι from pullback.condition, Category.assoc]
  · change σ' ≫ ε ≫ i = (W.ι ≫ τ) ≫ a₀
    rw [← Category.assoc, hσi, Category.assoc, ha₀, Category.assoc]
  · intro x hx
    have hgen : W.ι (genericPoint W.toScheme) = genericPoint T :=
      W.ι.base_genericPoint_eq_of_denseRange
        (W.ι.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)) (genericPoint_spec T)
    obtain ⟨y, hy⟩ : j x ∈ Set.range ε.base := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hx]
      exact ⟨genericPoint W.toScheme, hgen⟩
    obtain ⟨z, -, hzy⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
    have he : ε (e z) = j x := (congrArg (fun u ↦ ε u) hzy).trans hy
    have hg : q (e z) = genericPoint W.toScheme := by
      apply W.ι.isOpenEmbedding.injective
      rw [hgen, ← Scheme.Hom.comp_apply,
        show q ≫ W.ι = ε ≫ π from pullback.condition.symm, Scheme.Hom.comp_apply, he, hx]
    refine ⟨z, congrArg (fun u ↦ i u) he, ?_⟩
    intro O hO
    change q (e z) ∈ O
    rw [hg]
    obtain ⟨w, hw⟩ := hO
    exact (genericPoint_specializes w).mem_open O.isOpen hw

end PointedCurveFibration

end AlgebraicGeometry
