/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalSurface.Vertex

/-! # The stalk of a finite curve through the vertex is not constant -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open Algebra.QuarticSurface

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface

attribute [local instance] Algebra.QuarticSurface.isDomain

private theorem evalZero_image {R : CommRingCat.{0}} (f : CommRingCat.of Coord ⟶ R)
    (hx : f x = 0) (hy : f y = 0) (hz : f z = 0) (s : Spec R) :
    Spec.map f s = vertex := by
  let i : CommRingCat.of (ZMod 3) ⟶ R :=
    CommRingCat.ofHom (f.hom.comp ((AdjoinRoot.of equation).comp (Polynomial.C.comp Polynomial.C)))
  have he : f = CommRingCat.ofHom evalZero ≫ i := by
    apply CommRingCat.hom_ext
    change f.hom = i.hom.comp evalZero
    apply Algebra.QuarticSurface.ext
    · rw [RingHom.comp_apply, evalZero_x, map_zero]; exact hx
    · rw [RingHom.comp_apply, evalZero_y, map_zero]; exact hy
    · rw [RingHom.comp_apply, evalZero_z, map_zero]; exact hz
  rw [he, Spec.map_comp, Scheme.Hom.comp_apply]
  exact congrArg origin (Subsingleton.elim _ _)

variable (C : ClosedCurve base)

/-- The generic point of a finite one-dimensional source cannot have
closed image. Otherwise the whole curve would be a discrete fibre. -/
theorem generic_ne_vertex : C.inclusion (genericPoint C.normalized) ≠ vertex := by
  intro he
  have hs : C.inclusion ⁻¹' {vertex} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    exact ((genericPoint_specializes t).map C.inclusion.continuous).mem_closed closed_vertex he
  have h := C.inclusion.isDiscrete_preimage_singleton vertex
  rw [hs, isDiscrete_univ_iff] at h
  have hd := topologicalKrullDim_zero_of_discreteTopology C.normalized
  rw [C.dimension_normalized] at hd
  exact not_le_of_gt zero_lt_one hd

/-- Restrict the coordinates to the local ring of a branch. -/
def branchMap (v : C.normalized) : CommRingCat.of Coord ⟶ C.normalized.presheaf.stalk v :=
  Spec.preimage (C.normalized.fromSpecStalk v ≫ C.inclusion)

theorem nonconstant (v : C.normalized) :
    ¬(branchMap C v x = 0 ∧ branchMap C v y = 0 ∧ branchMap C v z = 0) := by
  rintro ⟨hx, hy, hz⟩
  have hs : genericPoint C.normalized ∈ Set.range (C.normalized.fromSpecStalk v) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes v
  obtain ⟨s, he⟩ := hs
  apply generic_ne_vertex C
  have h := evalZero_image (branchMap C v) hx hy hz s
  rw [branchMap, Spec.map_preimage, Scheme.Hom.comp_apply, he] at h
  exact h

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface
