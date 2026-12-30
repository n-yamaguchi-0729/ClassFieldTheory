/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorSection

/-! # The coniveau boundary from the generic point to a prime divisor

This construction uses punctured neighbourhoods, without requiring the
point to be closed. Its kernel consists of the generic classes extending
as sections to some neighbourhood of the point. -/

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

variable [IsIntegral X] [NoetherianSpace X] (x : X)
    [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- Evaluate the local boundary using a chosen representative on a punctured open. -/
def codimOneValue (a : PointH F (η) 0) : PointH F x 1 :=
  let e := exists_puncturedSection x a
  codimOneSection F x e.choose_spec.choose e.choose_spec.choose_spec.choose

private theorem codimOneValue_section (h : x ∈ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneValue x (genericSection F _ (punctured_generic_mem h) s) =
      codimOneSection F x h s :=
  codimOneSection_eq _ h _ s
    ((exists_puncturedSection x (genericSection F _ (punctured_generic_mem h) s)).choose_spec
      |>.choose_spec.choose_spec)

private theorem exists_common_puncturedSection (a b : PointH F (η) 0) :
    ∃ (U : X.Opens) (h : x ∈ U) (s t : F.obj.obj (op (testObj (U ⊓ awayPoint x)))),
      genericSection F _ (punctured_generic_mem h) s = a ∧
      genericSection F _ (punctured_generic_mem h) t = b := by
  obtain ⟨U, hu, s, rfl⟩ := exists_puncturedSection x a
  obtain ⟨V, hv, t, rfl⟩ := exists_puncturedSection x b
  have hw : x ∈ U ⊓ V := ⟨hu, hv⟩
  exact ⟨U ⊓ V, hw, _, _,
    genericSection_res (punctured_generic_mem hw) (inf_le_inf_right _ inf_le_left) s,
    genericSection_res (punctured_generic_mem hw) (inf_le_inf_right _ inf_le_right) t⟩

variable (F) in
/-- The connecting homomorphism at a codimension-one point. -/
def codimOneBoundary : PointH F (η) 0 →+ PointH F x 1 where
  toFun := codimOneValue x
  map_zero' := by
    have h := codimOneValue_section (F := F) x (U := ⊤) trivial 0
    rw [map_zero, map_zero] at h
    exact h
  map_add' a b := by
    obtain ⟨U, h, s, t, rfl, rfl⟩ := exists_common_puncturedSection x a b
    rw [← map_add, codimOneValue_section x h, codimOneValue_section x h,
      codimOneValue_section x h, map_add]

theorem codimOneBoundary_section (h : x ∈ U)
    (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneBoundary F x (genericSection F _ (punctured_generic_mem h) s) =
      codimOneSection F x h s :=
  codimOneValue_section x h s

theorem codimOneBoundary_eq_zero_iff (a : PointH F (η) 0) :
    codimOneBoundary F x a = 0 ↔
      ∃ (U : X.Opens) (_ : x ∈ U) (h : η ∈ U) (s : F.obj.obj (op (testObj U))),
        genericSection F U h s = a := by
  constructor
  · obtain ⟨U, hu, s, rfl⟩ := exists_puncturedSection x a
    rw [codimOneBoundary_section x hu, codimOneSection, AddMonoidHom.comp_apply,
      pointClass_eq_zero_iff]
    rintro ⟨V, hv, i, he⟩
    rw [closureSectionBoundary_res, closureSectionBoundary_eq_zero_iff] at he
    obtain ⟨b, hb⟩ := he
    have hg := punctured_generic_mem hv
    refine ⟨V, hv, hg.1, b, ?_⟩
    rw [← genericSection_res hg (inf_le_left : V ⊓ awayPoint x ≤ V), hb, genericSection_res]
  · rintro ⟨U, h, hu, s, rfl⟩
    rw [← genericSection_res (punctured_generic_mem h) (inf_le_left : U ⊓ awayPoint x ≤ U),
      codimOneBoundary_section x h, codimOneSection, AddMonoidHom.comp_apply]
    have e : closureSectionBoundary F x U
        (F.obj.map (testMap (inf_le_left : U ⊓ awayPoint x ≤ U)).op s) = 0 :=
      (closureSectionBoundary_eq_zero_iff _).mpr ⟨s, rfl⟩
    rw [e, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich
