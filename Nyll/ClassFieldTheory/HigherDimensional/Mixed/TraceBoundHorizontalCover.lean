/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundIntegerNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceGaloisFactors
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalGenericFibre
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity

/-! # The uniform boundary condition in the norm of a horizontal component

The component of the restricted cover is itself a horizontal curve.
Its number field is selected from the curve, and Galois transitivity
identifies all factors of the fibre with this one extension.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory KatoSaito

variable {X T : Scheme.{u}} {U : X.Opens} [ConnectedSpace U.toScheme] [IsIntegral T]
    (W : FiniteEtale U.toScheme) [IsGalois W] (x : T ⟶ U.toScheme)
    (V : FiniteEtale T) [ConnectedSpace V.left]
    (l : V.left ⟶ W.left) (hl : l ≫ W.hom = V.hom ≫ x)
    [Mono (Limits.pullback.lift l V.hom hl)]
    (t : T ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (g : Spec (.of (𝓞 K)) ⟶ X) (hj : j ≫ g = x ≫ U.ι) (hg : g ⁻¹ᵁ U = j.opensRange)

include hl in
/-- The ray group cut out on a horizontal curve by the common ambient power
maps into the norm group of any connected component of the restricted cover. -/
theorem GlobalTraceBound.horizontal_condition_mem_normSubgroup
    {r : ℕ} (h : GlobalTraceBound W.hom r) (a : (CurveModel.horizontal K j).Group)
    (ha : a ∈ (CurveRestriction.horizontal K j g hj hg).condition (boundaryPower U r)) :
    (curveEquiv t (.horizontal K j)).symm a ∈ normSubgroup t V := by
  have := (CurveModel.horizontal K j).normal
  obtain ⟨_, _⟩ := normal_cover V
  have hd := dimension_cover (CurveModel.horizontal K j).dimension.le V
  let f : V.left ⟶ T := V.hom
  have : IsFiniteEtale f := V.prop
  have : Surjective f := IsFiniteEtale.surjective f
  have hn : ¬ IsClosed ({(f ≫ t) (genericPoint V.left)} :
      Set (Spec (.of (ULift.{u} ℤ)))) := by
    rw [specULiftZIsTerminal.hom_ext (f ≫ t) (specULiftZIsTerminal.from V.left),
      generic_base_eq f]
    exact horizontal_base K j
  obtain ⟨L, _, _, i, _⟩ := (f ≫ t).exists_horizontal_open hd hn
  obtain ⟨_, hf⟩ := Arithmetic.exists_algebra_of_model_map K L j i f
  have := mono_horizontal_genericSource_lift K L j i f hf
  have hs : TraceChartFactors W.hom (Arithmetic.genericSource K j ≫ x) L :=
    traceChartFactors_of_curve W x V l hl (Arithmetic.genericSource K j)
      (Arithmetic.genericSource L i) (horizontal_genericSource_comp K L j i f hf)
  apply (horizontalEquiv_norm t V K j L i hf _).mp
  change (horizontalEquiv K j t ((horizontalEquiv K j t).symm a)).toMul ∈ _
  erw [(horizontalEquiv K j t).apply_symm_apply a]
  exact h.integerRayCondition_le_push hj hs hg i f hf ha

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
