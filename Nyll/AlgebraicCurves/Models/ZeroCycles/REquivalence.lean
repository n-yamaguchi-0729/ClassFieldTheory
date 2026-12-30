/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.REquivalence
public import Nyll.AlgebraicCurves.Models.ZeroCycles.Rational
public import Nyll.SchemeTheory.Cycles.Zero.Retraction
public import Nyll.AlgebraicCurves.Models.ZeroCycles.FieldPoint

/-! # R-equivalence and Chow groups of zero-cycles -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicCurve

namespace AlgebraicGeometry

variable {X Y Z : Scheme.{u}} {E : Type u} [Field E] {f : X ⟶ Y}
    {x y : Spec (.of E) ⟶ X}
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) [IsProper p] [IsProper f]

/-- For a proper morphism, properness of either point is sufficient when
the two images in the base coincide. -/
theorem REquivalent.isProper (h : REquivalent f x y) [IsProper x] : IsProper y := by
  have : IsProper (y ≫ f) := h.comp_eq ▸ inferInstanceAs (IsProper (x ≫ f))
  exact IsProper.of_comp y f

/-- R-equivalent points give rationally equivalent zero-cycles, counting
residual multiplicities. No perfection hypothesis on the field is needed. -/
theorem REquivalent.classOf_eq (h : REquivalent f x y) [hx : IsProper x] [hy : IsProper y] :
    let := LocallyOfFiniteType.jacobsonSpace p
    ChowZero.classOf p (ZeroCycle.fieldPoint x) = ChowZero.classOf p (ZeroCycle.fieldPoint y) := by
  intro jac
  revert hx hy
  induction h with
  | refl => intro _ _; rfl
  | line m t hm u v hu hv =>
    intro hx hy
    have he : (u ≫ m) ≫ f = t := by
      rw [Category.assoc, hm, ← Category.assoc, hu, Category.id_comp]
    have : IsProper t := he ▸ inferInstanceAs (IsProper ((u ≫ m) ≫ f))
    have : IsProper (m ≫ f) := hm.symm ▸ inferInstanceAs (IsProper (ProjSpace.π E 1 ≫ t))
    have : IsProper m := IsProper.of_comp m f
    have : IsProper u := IsProper.of_comp u m
    have : IsProper v := IsProper.of_comp v m
    exact ChowZero.classOf_fieldPoint_eq (ProjSpace.π E 1) p m
      (CurveModel.degree_injective_projectiveLine E) u v hu hv
  | @trans a b c h₁ _ s t =>
    intro hx hy
    have : IsProper b := h₁.isProper
    exact Eq.trans s t

/-- A proper map with universally R-trivial fibres and a section induces
an isomorphism of Chow groups. -/
theorem HasRTrivialFibers.push_bijective (h : HasRTrivialFibers f)
    (q : Y ⟶ Spec (.of k)) [IsProper q] (hf : f ≫ q = p)
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) :
    Function.Bijective (ChowZero.push p q f hf) := by
  have : IsProper (s ≫ f) := hs.symm ▸ inferInstanceAs (IsProper (𝟙 Y))
  have : IsProper s := IsProper.of_comp s f
  apply ChowZero.push_bijective_of_fieldPoint p q f s hf _ hs
  intro jac E _ x _
  refine REquivalent.classOf_eq p (h E x ((x ≫ f) ≫ s) ?_)
  rw [Category.assoc, hs, Category.comp_id]

end AlgebraicGeometry
