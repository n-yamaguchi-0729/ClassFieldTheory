/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ClosedFibres
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilImage
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveFibres

/-! # Point classes on the open image of a pencil -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.PointedCurveFibration

open ZeroCycle

/-- Every closed point in the common open comes with multiplicity one
from a smooth proper fibre of the pencil. The assertion holds after
arbitrary shrinking of the parameter scheme. -/
theorem exists_push_point_of_mem_openImage {k : Type u} [Field k] [PerfectField k]
    {X : Scheme.{u}} [JacobsonSpace X] {p : X ⟶ Spec (.of k)}
    (F : PointedCurveFibration p) (O : F.W.Opens)
    (x : closedPoints X) (hx : x.val ∈ F.openImage O) :
    ∃ w : closedPoints F.W, w.val ∈ O ∧
      let j := F.π.fiberι w.val ≫ F.i
      ∃ (_ : IsFinite j) (b : closedPoints (F.π.fiber w.val)), push j (point b) = point x := by
  obtain ⟨z, hz, hzx⟩ := (F.mem_openImage_iff O x.val).mp hx
  have := F.open_source
  have := F.open_target
  have := F.smooth
  have := F.smoothBase
  have : Smooth F.π := SmoothOfRelativeDimension.smooth 1 F.π
  have : Smooth F.toBase := SmoothOfRelativeDimension.smooth 1 F.toBase
  have : LocallyOfFiniteType (F.i ≫ p) := by rw [F.comm]; infer_instance
  have : LocallyOfFiniteType F.i := locallyOfFiniteType_of_comp F.i p
  have : JacobsonSpace F.W := LocallyOfFiniteType.jacobsonSpace F.toBase
  have : JacobsonSpace F.Y := LocallyOfFiniteType.jacobsonSpace F.π
  have hzc : IsClosed ({z} : Set F.U) := by
    have he : (F.e ≫ F.i).base ⁻¹' {x.val} = ({z} : Set F.U) := by
      ext t
      change (F.e ≫ F.i) t = x.val ↔ t = z
      rw [← hzx]
      exact (F.e ≫ F.i).isOpenEmbedding.injective.eq_iff
    rw [← he]
    exact x.property.preimage (F.e ≫ F.i).continuous
  let a : closedPoints F.U := ⟨z, hzc⟩
  let y := F.e.onClosedPoints a
  let w := F.π.onClosedPoints y
  obtain ⟨b, hb⟩ := exists_push_point_of_closedFibre F.π y
  have := F.π.isClosedImmersion_fiberι_of_closedPoint w
  have hfin := (F.closedFibre w).1
  refine ⟨w, hz, hfin, b, ?_⟩
  have hy : push F.e (point a) = point y := by
    rw [push_point, Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul]
  have ha : (F.e ≫ F.i).onClosedPoints a = x := Subtype.ext hzx
  rw [push_comp, AddMonoidHom.comp_apply]
  change push (F.π.fiberι w.val) (point b) = point y at hb
  rw [hb, ← hy, ← AddMonoidHom.comp_apply, ← push_comp, push_point,
    Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul, ha]

end AlgebraicGeometry.PointedCurveFibration
