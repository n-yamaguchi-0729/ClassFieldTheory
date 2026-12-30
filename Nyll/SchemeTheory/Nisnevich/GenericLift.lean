/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldSections
public import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.SpreadingOut

/-! # Lifting Nisnevich sections over a dense open -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} [IsIntegral X]

/-- A section over an integral scheme lifts along a Nisnevich
epimorphism on a Zariski neighbourhood of the generic point. We spread
out the rational point of the étale lift, keeping its map to the base. -/
theorem exists_lift_on_dense_open
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (f : F ⟶ G) [Epi f]
    (s : G.obj.obj (op (Scheme.Etale.mk (𝟙 X)))) :
    ∃ (U : X.Opens) (_ : genericPoint X ∈ U)
      (r : Scheme.Etale.mk U.ι ⟶ Scheme.Etale.mk (𝟙 X))
      (t : F.obj.obj (op (Scheme.Etale.mk U.ι))),
      f.hom.app (op (Scheme.Etale.mk U.ι)) t = G.obj.map r.op s := by
  let T := Scheme.Etale.mk (𝟙 X)
  let x : Spec (.of X.functionField) ⟶ T.left := X.fromSpecStalk (genericPoint X)
  obtain ⟨V, j, y, t, hy, h⟩ := exists_lift_at_fieldPoint f x s
  have hj : j.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w j)
  let g : V.left ⟶ X := V.hom
  have : Etale g := V.prop
  have he : y ≫ g = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X := by
    rw [Category.comp_id]
    exact (congrArg (fun l : V.left ⟶ X => y ≫ l) hj.symm).trans hy
  obtain ⟨U, hU, i, _, hi⟩ := spread_out_of_isGermInjective' (𝟙 X) g y he
  let q : Scheme.Etale.mk U.ι ⟶ V :=
    MorphismProperty.Over.homMk i (hi.trans (Category.comp_id _))
  refine ⟨U, hU, q ≫ j, F.obj.map q.op t, ?_⟩
  rw [NatTrans.naturality_apply f.hom, h, op_comp, G.obj.map_comp]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich
