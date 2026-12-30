/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.SurfaceBranchSymbol
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNormalizationFunction
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchMorphism
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchComponent

/-! # Pullback of rational functions on normalized branches -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Surface

open Wiesend.Mixed MilnorSupport Puncture RingMilnor

attribute [local instance] isIntegral_integralComponentAt

variable {X Y : Scheme.{u}} (g : Y ⟶ X) [IsFinite g]

private theorem component_pullResidue {w : Y} (t : Branch w) {r : X} (h : g t.val = r)
    (A : NormalizedComponent r) (B : NormalizedComponent t.val) (a : K (X.residueField r) 1) :
    Units.map (B.projection.denseFieldMap B.birational.isDominant.denseRange).toMonoidHom
        (curveFunction t.val (Branch.pullResidue g t h a)).toMul =
      Units.map ((A.map B g h).denseFieldMap (A.map_dense B g h)).toMonoidHom
        (Units.map (A.projection.denseFieldMap A.birational.isDominant.denseRange).toMonoidHom
          (curveFunction r a).toMul) := by
  subst r
  have hd := (integralComponentMap g t.val).surjective.denseRange
  rw [Branch.pullResidue_rfl, ← curveFunction_map g t.val hd a]
  apply Units.ext
  exact DFunLike.congr_fun (NormalizedComponent.map_field B g A hd).symm
    ((curveFunction (g t.val) a).toMul : (integralComponentAt (g t.val)).subscheme.functionField)

variable [NoetherianSpace X] [NoetherianSpace Y]

theorem normalizedCurveFunction_pullResidue
    (hd : ∀ x : closedPoints X, coheight x.val = 2)
    (hdY : ∀ w : closedPoints Y, coheight w.val = 2)
    {w : closedPoints Y} {x : closedPoints X} (t : Branch w.val) (r : Branch x.val)
    (h : g t.val = r.val) (A : NormalizedComponent r.val) (B : NormalizedComponent t.val)
    (a : K (X.residueField r.val) 1) :
    (normalizedCurveFunction (curveOfBranch hdY t) B.projection B.birational
        (Branch.pullResidue g t h a)).toMul =
      Units.map ((A.map B g h).denseFieldMap (A.map_dense B g h)).toMonoidHom
        (normalizedCurveFunction (curveOfBranch hd r) A.projection A.birational a).toMul :=
  component_pullResidue g t h A B a

end HigherDimensionalClassFieldTheory.KatoSaito.Surface
