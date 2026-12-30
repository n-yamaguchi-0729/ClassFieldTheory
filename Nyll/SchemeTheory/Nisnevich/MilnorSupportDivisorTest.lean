/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorExcision
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorKernel

/-! # Comparing relative boundaries on an étale neighbourhood

If the value of a section off the divisor is zero modulo the
congruence subgroup then its boundary vanishes after shrinking
around the point. This tests equality of relative boundary classes
on a pointed Nisnevich chart. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support TopologicalSpace Order RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} {d : ℕ}
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "η" => genericPoint X
local notation "𝓖" n:max => relative (symbolsFunctor n) I

variable {P : X.Etale} {y : P.left}
    [IsIntegral P.left] [NoetherianSpace P.left]
    [IsDiscreteValuationRing (P.left.presheaf.stalk y)]

local notation "q" P:max t:max => modulusSymbol (I.comap (schemeMap P)) t d
local notation "rval" P:max t:max => relativeValue I P (generic_mem_awayPoint t) d

omit [IsIntegral X] in
theorem exists_testClosureRes_zero_of_modulus (hy : y ∈ (I.comap (schemeMap P)).support)
    (s : (𝓖 d).obj.obj (op (openTest P (awayPoint y))))
    (hs : (q P y) ((rval P y) s) = 0) :
    ∃ D : P.left.Opens, y ∈ D ∧ testClosureRes (𝓖 d) P y D 1
      (supportSectionBoundary (𝓖 d) (openInclusion P (awayPoint y)) s) = 0 := by
  obtain ⟨a, ha', ha''⟩ := (modulusSymbol_eq_zero_iff _ _ _).mp hs
  obtain ⟨A, ha, b, t, hb, ht⟩ := exists_relative_germ I y hy a ha'
  have hA := (genericPoint_specializes y).mem_open A.isOpen ha
  have he : (rval P y) s = relativeValue I P hA d t := by
    refine ha''.symm.trans ?_
    rw [← hb, germ_comp_stalk y ha hA, relativeValue, AddMonoidHom.comp_apply, ht, value_raw]
  obtain ⟨B, hB, i, j, hij⟩ := relativeValue_eq I P _ _ s t he
  obtain ⟨E, he, hE⟩ := exists_near_puncture y B hB
  let D := E ⊓ A
  have k : D ⊓ awayPoint y ≤ B := (inf_le_inf_right _ (inf_le_left : D ≤ E)).trans hE
  have l : D ≤ A := inf_le_right
  refine ⟨D, ⟨he, ha⟩, ?_⟩
  rw [testClosureRes_boundary, supportSectionBoundary_eq_zero_iff]
  refine ⟨(𝓖 d).obj.map (inside (U := P) l).op t, ?_⟩
  have h := congrArg ((𝓖 d).obj.map (inside (U := P) k).op) hij
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    inside_comp, inside_comp] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inside_comp]
  exact h.symm

variable {x : X} [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem codimOneRelative_eq_of_section (hx : x ∈ I.support) (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH (𝓖 d) x U 1) (s : (𝓖 d).obj.obj (op (openTest P (awayPoint y))))
    (hs : onClosure (𝓖 d) c g 1 a = supportSectionBoundary (𝓖 d) (openInclusion P (awayPoint y)) s)
    (t : (𝓖 d).obj.obj (op (testObj (U ⊓ awayPoint x))))
    (ht : (q P y) (pullField P d (milnorGenericRelativeEquiv I hi d
      (genericSection (𝓖 d) _ (punctured_generic_mem h) t))) = (q P y) ((rval P y) s)) :
    codimOneRelative I hi x d (milnorGenericRelativeEquiv I hi d
      (genericSection (𝓖 d) _ (punctured_generic_mem h) t)) = pointClass (𝓖 d) x h 1 a := by
  let u := (𝓖 d).obj.map (toOpen P (c.outside g)).op t
  have he : (q P y) ((rval P y) (u - s)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact (congrArg (q P y)
      (relativeValue_toOpen_generic I hi P (c.outside g) _ (punctured_generic_mem h) t)).trans ht
  have hy : y ∈ (I.comap (schemeMap P)).support := by
    rw [IdealSheafData.support_comap]
    exact show schemeMap P y ∈ I.support from c.over.symm ▸ hx
  obtain ⟨D, hy, hd⟩ := exists_testClosureRes_zero_of_modulus I hy (u - s) he
  rw [codimOneRelative_section I hi x h, codimOneSection, AddMonoidHom.comp_apply,
    ← sub_eq_zero, ← map_sub]
  apply pointClass_zero_of_test h c g _ D hy
  rw [map_sub (onClosure _ _ _ _), onClosure_boundary, hs, ← map_sub]
  exact hd

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
