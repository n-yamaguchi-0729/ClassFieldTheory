/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveNormImage
public import Nyll.ProCGroups.Topologies.DenseOpenQuotient

/-! # The norm quotient is unchanged by henselization -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : Y ⟶ Spec (.of k)) [IsCurve k d] [SmoothOfRelativeDimension 1 d]
    (f : X ⟶ Y) [IsFiniteEtale f] (h : f ≫ d = c)

/-- The map from henselian to complete classes induces an isomorphism
on the actual quotients by the two norm subgroups. -/
def henselianCurveNormEquiv :
    (henselianCurveClasses d ⧸ (henselianCurvePush c d f h).toAddMonoidHom.range) ≃ₜ+
      (CurveClasses d ⧸ (curvePush c d f h).range) :=
  ProCGroups.denseOpenQuotientAddEquiv (henselianCurveClasses d).subtype continuous_subtypeVal
    (dense_henselianCurveClasses d).denseRange_subtypeVal _
    ⟨(curvePush c d f h).range, isOpen_curvePush_range c d f h⟩ (comap_curvePush_range c d f h)

theorem henselianCurveNormEquiv_mk (a : henselianCurveClasses d) :
    henselianCurveNormEquiv c d f h
      (QuotientAddGroup.mk' (henselianCurvePush c d f h).toAddMonoidHom.range a) =
      QuotientAddGroup.mk' (curvePush c d f h).range a.val := rfl

end HigherDimensionalClassFieldTheory.Wiesend
