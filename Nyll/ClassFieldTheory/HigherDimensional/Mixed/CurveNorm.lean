/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormSubgroup
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # Norm subgroups in arithmetic, geometric and number field coordinates -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- Image of the full topological class group of a finite étale
cover. In particular the real and complex terms are included. -/
def normSubgroup (W : FiniteEtale X) : AddSubgroup (Classes p) :=
  (push (W.hom ≫ p) p W.hom).range

variable (W : FiniteEtale X)

/-- Identification of the actual norm groups in the two presentations,
including when the covers are not connected. -/
theorem geometricEquiv_norm {k : Type u} [Field k] [Finite k]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]
    (a : Classes p) :
    geometricEquiv p c a ∈ Wiesend.normSubgroup c W ↔ a ∈ normSubgroup p W := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨d, rfl⟩ := (geometricEquiv (W.hom ≫ p) (W.hom ≫ c)).surjective b
    exact ⟨d, (geometricEquiv p c).injective
      ((geometricEquiv_push (W.hom ≫ p) (W.hom ≫ c) p c W.hom rfl d).trans hb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨geometricEquiv (W.hom ≫ p) (W.hom ≫ c) b,
      (geometricEquiv_push (W.hom ≫ p) (W.hom ≫ c) p c W.hom rfl b).symm⟩

variable [IsIntegral X]

/-- Horizontal norms transport in both directions to the number
field norm on the idèle classes modulo the interior units. -/
theorem horizontalEquiv_norm [IsIntegral W.left]
    (K : Type u) [Field K] [NumberField K] (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (i : W.left ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (hf : W.hom ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))
    (a : Classes p) :
    (horizontalEquiv K j p a).toMul ∈ (Arithmetic.push K L j i W.hom hf).toMonoidHom.range ↔
      a ∈ normSubgroup p W := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨d, hd⟩ := (horizontalEquiv L i (W.hom ≫ p)).surjective (Additive.ofMul b)
    refine ⟨d, (horizontalEquiv K j p).injective (Additive.toMul.injective ?_)⟩
    rw [horizontalEquiv_push K j p L i (W.hom ≫ p) W.hom hf, hd]
    exact hb
  · rintro ⟨d, rfl⟩
    exact ⟨_, (horizontalEquiv_push K j p L i (W.hom ≫ p) W.hom hf d).symm⟩

/-- Openness for either kind of normalized arithmetic curve follows
from the corresponding classical theorem. -/
theorem isOpen_curve_norm [ConnectedSpace W.left] (m : CurveModel X) :
    IsOpen (normSubgroup p W : Set (Classes p)) := by
  cases m with
  | vertical v c =>
    have he : (normSubgroup p W : Set (Classes p)) =
        (geometricEquiv p c) ⁻¹' (Wiesend.normSubgroup c W : Set _) :=
      Set.ext fun a => (geometricEquiv_norm p W c a).symm
    rw [he]
    exact (Wiesend.isOpen_normSubgroup c W).preimage (geometricEquiv p c).continuous
  | horizontal K j =>
    have := (CurveModel.horizontal K j).normal
    obtain ⟨_, _⟩ := normal_cover W
    let f : W.left ⟶ X := W.hom
    have : IsFiniteEtale f := W.prop
    have : Surjective f := IsFiniteEtale.surjective f
    have hd := (topologicalKrullDim_eq_of_isIntegralHom_of_surjective f).le.trans
      (CurveModel.horizontal K j).dimension.le
    have hn : ¬ IsClosed ({(f ≫ p) (genericPoint W.left)} :
        Set (Spec (.of (ULift.{u} ℤ)))) := by
      rw [specULiftZIsTerminal.hom_ext (f ≫ p) (specULiftZIsTerminal.from W.left),
        generic_base_eq f]
      exact horizontal_base K j
    obtain ⟨L, _, _, i, _⟩ := (f ≫ p).exists_horizontal_open hd hn
    obtain ⟨_, hf⟩ := Arithmetic.exists_algebra_of_model_map K L j i f
    have he : (normSubgroup p W : Set (Classes p)) =
        (fun a => (horizontalEquiv K j p a).toMul) ⁻¹'
          ((Arithmetic.push K L j i f hf).toMonoidHom.range : Set _) :=
      Set.ext fun a => (horizontalEquiv_norm p W K j L i hf a).symm
    rw [he]
    exact (Arithmetic.isOpen_classNorm_range K L _ _
      (Arithmetic.maps_places K L j i f hf)).preimage (horizontalEquiv K j p).continuous

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
