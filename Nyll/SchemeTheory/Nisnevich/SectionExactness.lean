/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Exactness on sections at the middle term of a left exact sequence -/

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]

/-- In a left exact sequence of abelian sheaves the kernel can be
tested on each object. -/
theorem exact_sections_of_mono
    {S : ShortComplex (Sheaf J AddCommGrpCat.{w})} (hS : S.Exact) [Mono S.f] (U : C) :
    Function.Exact (S.f.hom.app (op U)) (S.g.hom.app (op U)) := by
  let E := sheafToPresheaf J AddCommGrpCat.{w} ⋙
    (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op U)
  exact (ShortComplex.ab_exact_iff_function_exact (S.map E)).mp
    (hS.map_of_mono_of_preservesKernel E inferInstance inferInstance)

theorem kernel_sections_eq_zero_iff
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) (U : C) (x : F.obj.obj (op U)) :
    f.hom.app (op U) x = 0 ↔ ∃ y, (kernel.ι f).hom.app (op U) y = x :=
  exact_sections_of_mono (ShortComplex.kernelSequence_exact f) U x

theorem cokernel_sections_eq_zero_iff
    {F G : Sheaf J AddCommGrpCat.{w}} (f : F ⟶ G) [Mono f] (U : C) (x : G.obj.obj (op U)) :
    (cokernel.π f).hom.app (op U) x = 0 ↔ ∃ y, f.hom.app (op U) y = x := by
  have : Mono (ShortComplex.cokernelSequence f).f := inferInstanceAs (Mono f)
  exact exact_sections_of_mono (ShortComplex.cokernelSequence_exact f) U x

end CategoryTheory.Sheaf
