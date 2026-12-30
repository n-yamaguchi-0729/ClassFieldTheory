/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceNormalPrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveExtensionRelations
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.UniformModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InteriorComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenNormalization

/-! # From the curve relations to the cohomology of the ambient surface -/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport

variable {X : Scheme.{u}} {U : X.Opens} [IsIntegral X]
    (q : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper q]
    (p : U.toScheme ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (hd : topologicalKrullDim X = 2)
    [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (hU : IsRegular U.toScheme)

local notation "e" => pointDegree q hd hU

omit [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsNoetherian X]
    [AlgebraicGeometry.IsNormal X] [JacobsonSpace X] in
theorem exists_fullSupport_le (I : Modulus U) :
    ∃ J : Modulus U, J ≤ I ∧ J.val.support = U.compl := by
  obtain ⟨M, hM, he⟩ := exists_modulus_full_support U I.val ((isModulus_iff U _).mp I.property)
  exact ⟨⟨M, (isModulus_iff U _).mpr (fun _ hx => by rw [he]; exact fun h => h hx)⟩, hM, he⟩

/-- The modulus on each curve may depend on the curve. This direction does
not use a totally imaginary subfield or dominance of the structure morphism. -/
theorem respectsCurveRelations_interiorCycle (I : Modulus U) :
    RespectsCurveRelations p (interiorCycle e I) := by
  let := p.arithmetic_jacobson
  intro C
  let r := CurveRestriction.ofFinite q C.inclusion C.model
  let c := CurveRestriction.curvePoint q C r
  have hc : c.val ∈ U := CurveRestriction.curvePoint_mem q C r
  obtain ⟨J, hJ⟩ := exists_interiorCycle_curvePrincipal q hd hU I c hc
  obtain ⟨n, hn⟩ := CurveRestriction.exists_curve_relation q C r J (coheight_curve hd c)
  refine ⟨r.condition (boundaryPower U n), ?_⟩
  rw [← r.cycleMap_ker]
  intro z hz
  obtain ⟨b, hb, h⟩ := hn z hz
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← hb]
  exact hJ b h

variable [IsIntegral U.toScheme] [IsDominant p]
    {L : Type v} [Field L] [NumberField L] [NumberField.IsTotallyComplex L]
    (ι : L →+* U.toScheme.functionField)

include ι in
/-- Simultaneously refine all the curve relations so that they vanish at a
specified stage of the relative surface group. -/
theorem exists_modulusRelations_le_interiorCycle_ker (I : Modulus U) :
    ∃ J, modulusRelations q p J ≤ (interiorCycle e I).ker :=
  (respectsCurveRelations_iff_modulus q p ι hU _).mp
    (respectsCurveRelations_interiorCycle q p hd hU I)

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
