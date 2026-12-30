/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorExcision
public import Nyll.SchemeTheory.Nisnevich.DivisorKernel

/-! # Comparing the local boundary to the residue on a test chart

A zero residue allows a section off a divisor to be extended across
it near its generic point. The chart need not isolate a closed point. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

variable {P : X.Etale} {y : P.left} {n : ℕ}

open RingMilnor

local notation "M" => absolute (symbolsFunctor (n + 1)) X

variable [IsIntegral P.left] [NoetherianSpace P.left]
    [IsDiscreteValuationRing (P.left.presheaf.stalk y)]

theorem exists_testClosureRes_zero_of_residue
    (s : (M).obj.obj (op (openTest P (awayPoint y))))
    (hs : stalkResidue y n (value P (generic_mem_awayPoint y) (n + 1) s) = 0) :
    ∃ D : P.left.Opens, y ∈ D ∧ testClosureRes (M) P y D 1
      (supportSectionBoundary (M) (openInclusion P (awayPoint y)) s) = 0 := by
  obtain ⟨A, ha, hA, b, hb⟩ := exists_germ_of_stalkResidue_zero y _ hs
  let t : (M).obj.obj (op (openTest P A)) := milnorTestSection P A (n + 1) b
  have he : value P (generic_mem_awayPoint y) (n + 1) s = value P hA (n + 1) t :=
    hb.symm.trans (value_raw P hA b).symm
  obtain ⟨B, hB, i, j, hij⟩ := (value_eq_iff P _ _ _ _).mp he
  obtain ⟨E, he, hE⟩ := exists_near_puncture y B hB
  let D := E ⊓ A
  have k : D ⊓ awayPoint y ≤ B := (inf_le_inf_right _ (inf_le_left : D ≤ E)).trans hE
  have l : D ≤ A := inf_le_right
  refine ⟨D, ⟨he, ha⟩, ?_⟩
  rw [testClosureRes_boundary, supportSectionBoundary_eq_zero_iff]
  refine ⟨(M).obj.map (inside (U := P) l).op t, ?_⟩
  have h := congrArg ((M).obj.map (inside (U := P) k).op) hij
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    inside_comp, inside_comp] at h
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inside_comp]
  exact h.symm

variable [IsIntegral X] [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem codimOneMilnor_eq_of_section (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH (M) x U 1) (s : (M).obj.obj (op (openTest P (awayPoint y))))
    (hs : onClosure (M) c g 1 a = supportSectionBoundary (M) (openInclusion P (awayPoint y)) s)
    (t : (M).obj.obj (op (testObj (U ⊓ awayPoint x))))
    (ht : stalkResidue y n (pullField P (n + 1) (milnorGenericEquiv X (n + 1)
      (genericSection (M) _ (punctured_generic_mem h) t))) =
        stalkResidue y n (value P (generic_mem_awayPoint y) (n + 1) s)) :
    codimOneMilnor x n (milnorGenericEquiv X (n + 1)
      (genericSection (M) _ (punctured_generic_mem h) t)) = pointClass (M) x h 1 a := by
  let u := (M).obj.map (toOpen P (c.outside g)).op t
  have he : stalkResidue y n (value P (generic_mem_awayPoint y) (n + 1) (u - s)) = 0 := by
    rw [map_sub, map_sub, sub_eq_zero]
    exact (congrArg (stalkResidue y n)
      (value_toOpen_generic P (c.outside g) _ (punctured_generic_mem h) t)).trans ht
  obtain ⟨D, hy, hd⟩ := exists_testClosureRes_zero_of_residue (u - s) he
  rw [codimOneMilnor_section x h, codimOneSection, AddMonoidHom.comp_apply,
    ← sub_eq_zero, ← map_sub]
  apply pointClass_zero_of_test h c g _ D hy
  rw [map_sub (onClosure _ _ _ _), onClosure_boundary, hs, ← map_sub]
  exact hd

end AlgebraicGeometry.Scheme.Nisnevich
