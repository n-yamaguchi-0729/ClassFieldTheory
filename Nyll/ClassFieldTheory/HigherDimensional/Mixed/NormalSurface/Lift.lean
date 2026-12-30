/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalSurface.Nonconstant
public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Branches
import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed

/-! # The quadratic extension splits over every normalized branch -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open Algebra.QuarticSurface

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface

attribute [local instance] Algebra.QuarticSurface.isDomain

open IsLocalRing

variable (C : ClosedCurve base)

private theorem branch_valuation (v : C.normalized) (hv : IsClosed ({v} : Set C.normalized)) :
    IsDiscreteValuationRing (C.normalized.presheaf.stalk v) := by
  let d : surface ⟶ Spec (.of (ZMod 3)) :=
    Spec.map (CommRingCat.ofHom ((AdjoinRoot.of equation).comp
      (Polynomial.C.comp Polynomial.C)))
  have : LocallyOfFiniteType (d ≫ specULiftZIsTerminal.from _) :=
    by rw [specULiftZIsTerminal.hom_ext (d ≫ specULiftZIsTerminal.from _) base]; exact finiteType
  have := locallyOfFiniteType_of_comp d (specULiftZIsTerminal.from _)
  have := smooth_curve_of_normal (k := ZMod 3) (C.inclusion ≫ d) C.dimension_normalized
  exact SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed
    (C.inclusion ≫ d) v hv

/-- All points of the normalization over the vertex contain the quadratic
field, even when the curve itself has a rational singular point there. -/
theorem sqrt_on_branch {E : Type} [Field E] [Finite E]
    (e : Spec (.of E) ⟶ C.normalized) (he : (e ≫ C.inclusion) (genericPoint _) = vertex) :
    IsSquare (-1 : E) := by
  let v := e (closedPoint E)
  have := Mixed.isFinite_fieldPoint C.base e
  have hv : IsClosed ({v} : Set C.normalized) := by
    rw [show v = e (genericPoint _) from congrArg e (Subsingleton.elim _ _),
      ← Set.image_singleton]
    exact e.isClosedMap _ isClosed_singleton
  have := branch_valuation C v hv
  let r : C.normalized.presheaf.stalk v ⟶ CommRingCat.of E := Scheme.stalkClosedPointTo e
  let f := branchMap C v
  have hc : Spec.map (f ≫ r) = e ≫ C.inclusion := by
    rw [Spec.map_comp, show Spec.map f = _ from Spec.map_preimage
        (C.normalized.fromSpecStalk v ≫ C.inclusion), ← Category.assoc,
      show Spec.map r ≫ C.normalized.fromSpecStalk v = e from
        Scheme.Spec_stalkClosedPointTo_fromSpecStalk e]
  have hh (a : Coord) (ha : evalZero a = 0) : r (f a) = 0 := by
    have hm := (mem_vertex a).mpr ha
    rw [← he, ← hc] at hm
    change r (f a) ∈ (genericPoint (Spec (.of E))).asIdeal at hm
    rw [genericPoint_eq_bot_of_affine] at hm
    exact hm
  obtain ⟨u, hu⟩ := sqrt_neg_one_of_branch f.hom r.hom (hh _ evalZero_x) (hh _ evalZero_y)
    (hh _ evalZero_z) (nonconstant C v)
  exact ⟨u, hu.symm.trans (pow_two _)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface
