/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNorm

/-! # Norm images in the coordinates of the two curve models

The finite pushforward attached to a pair of normalized curves computes
the image of the full class group of the cover. This comparison includes
the boundary terms. -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {T : Scheme.{u}} [IsIntegral T] (t : T ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType t] [QuasiCompact t] [IsSeparated t]
    (V : FiniteEtale T) [IsIntegral V.left] (n : CurveModel T) (m : CurveModel V.left)

/-- Finite pushforward on curve coordinates is the class-group pushforward. -/
theorem push_curveEquiv_symm (b : m.Group) :
    push (V.hom ≫ t) t V.hom ((curveEquiv (X := V.left) (V.hom ≫ t) m).symm b) =
      (curveEquiv t n).symm (m.finitePush n V.hom b) := by
  have he := fromTest_comp t n (𝟙 T) m V.hom
  simp only [Category.comp_id] at he
  rw [curveEquiv_symm, push_fromTest, curveEquiv_symm]
  simp only [Category.id_comp, he, AddMonoidHom.comp_apply]

/-- A class is a norm if and only if its coordinate is a norm in the model. -/
theorem curveEquiv_symm_mem_normSubgroup_iff (a : n.Group) :
    (curveEquiv t n).symm a ∈ normSubgroup t V ↔ a ∈ (m.finitePush n V.hom).range := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨c, rfl⟩ := (curveEquiv (X := V.left) (V.hom ≫ t) m).symm.surjective b
    exact ⟨c, (curveEquiv t n).symm.injective ((push_curveEquiv_symm t V n m c).symm.trans hb)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨_, push_curveEquiv_symm t V n m b⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
