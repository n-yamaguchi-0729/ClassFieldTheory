/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Cohomology
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallySurjective

import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.Abelian

/-! # Sections of epimorphisms on Nisnevich field points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- At a field-valued point, any section lifts along an epimorphism on
a neighbourhood admitting a lift of the given point over the same field. -/
theorem exists_lift_at_fieldPoint
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} (f : F ⟶ G) [Epi f]
    {U : X.Etale} (x : Spec (.of K) ⟶ U.left) (s : G.obj.obj (op U)) :
    ∃ (V : X.Etale) (g : V ⟶ U) (y : Spec (.of K) ⟶ V.left) (t : F.obj.obj (op V)),
      y ≫ g.left = x ∧ f.hom.app (op V) t = G.obj.map g.op s := by
  have : Sheaf.IsLocallySurjective f :=
    (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u + 1} f).mpr inferInstance
  obtain ⟨V, g, ⟨t, ht⟩, y, hy⟩ := Presheaf.imageSieve_mem X.smallNisnevichTopology f.hom s x
  exact ⟨V, g, y, t, hy, ht⟩

/-- Evaluation at the base of the small Nisnevich site of a field
takes epimorphisms to surjections. -/
theorem epi_surjective_field
    {F G : Sheaf (Spec (.of K)).smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (f : F ⟶ G) [Epi f] (U : (Spec (.of K)).Etale) [IsIso U.hom] :
    Function.Surjective (f.hom.app (op U)) := by
  intro s
  obtain ⟨V, g, y, t, hy, ht⟩ := exists_lift_at_fieldPoint f (inv U.hom) s
  let i : U ⟶ V := MorphismProperty.Over.homMk (U.hom ≫ y) (by
    rw [Category.assoc, ← MorphismProperty.Over.w g, ← Category.assoc y, hy,
      IsIso.inv_hom_id]
    exact Category.comp_id U.hom)
  have hi : i ≫ g = 𝟙 U := MorphismProperty.Over.Hom.ext (by
    change (U.hom ≫ y) ≫ g.left = 𝟙 _
    rw [Category.assoc, hy, IsIso.hom_inv_id])
  refine ⟨F.obj.map i.op t, ?_⟩
  rw [NatTrans.naturality_apply f.hom, ht, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← op_comp, hi, op_id, G.obj.map_id]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich
