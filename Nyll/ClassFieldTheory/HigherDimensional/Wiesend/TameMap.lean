/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveUnitMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveComparison

/-! # Functoriality of tame classes and the criterion on test curves -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y Z : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ q = p)

/-- Functoriality even for a morphism contracting some of the curves.
On such curves the degree alone already controls the transfer. -/
theorem wildSubgroup_le_comap_mapClasses :
    wildSubgroup p ≤ (wildSubgroup q).comap (mapClasses p q f hf) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  apply (wildSubgroup_le_iff p _).mpr
  intro C a ha
  obtain ⟨g, hg, h, he⟩ := exists_curve_transfer p q f hf C
  let t := tameQuotient q
  have ht : Continuous t := continuous_tameQuotient q
  have eq : t.comp ((mapClasses p q f hf).comp (fromCurve p C)) = t.comp g := by
    apply curve_hom_ext C.base
      (ht.comp ((continuous_mapClasses p q f hf).comp (continuous_fromCurve p C))) (ht.comp hg)
    intro b
    simp only [AddMonoidHom.comp_apply, he, fromCurve_cycles, mapClasses_cycles,
      ZeroCycle.push_comp]
  apply (QuotientAddGroup.eq_zero_iff (N := wildSubgroup q) _).mp
  refine (DFunLike.congr_fun eq a).trans ?_
  change tameQuotient q (g a) = 0
  rcases h with h | ⟨D, i, _, hi, rfl⟩
  · rw [AddMonoidHom.mem_ker.mp (h (curveUnits_le_ker C.base (curveWild_le_curveUnits C.base ha))),
      map_zero]
  · exact (QuotientAddGroup.eq_zero_iff _).mpr (curveWild_le_comap q D
      (curveWild_le_comap_curvePush C.base D.base i hi ha))

/-- The induced map on tame classes, defined on the quotient itself. -/
def tameMap : TameClasses p →+ TameClasses q :=
  QuotientAddGroup.map _ _ (mapClasses p q f hf) (wildSubgroup_le_comap_mapClasses p q f hf)

theorem tameMap_mk (a : Classes p) :
    tameMap p q f hf (tameQuotient p a) = tameQuotient q (mapClasses p q f hf a) := rfl

theorem tameMap_cycles (a : ZeroCycle X) :
    let := LocallyOfFiniteType.jacobsonSpace q
    tameMap p q f hf (tameQuotient p (cycles p a)) =
      tameQuotient q (cycles q (ZeroCycle.push f a)) := by
  intro jac
  rw [tameMap_mk, mapClasses_cycles]

theorem tameMap_id [QuasiCompact p] [IsSeparated p] :
    tameMap p p (𝟙 X) (Category.id_comp _) = AddMonoidHom.id _ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := tameCycles_surjective p a
  rw [AddMonoidHom.comp_apply, tameMap_cycles, ZeroCycle.push_id]
  rfl

theorem tameMap_comp (r : Z ⟶ Spec (.of k)) [LocallyOfFiniteType r] [QuasiCompact r]
    [IsSeparated r] (g : Y ⟶ Z) [LocallyOfFiniteType g] (hg : g ≫ r = q)
    (h : (f ≫ g) ≫ r = p) :
    tameMap p r (f ≫ g) h = (tameMap q r g hg).comp (tameMap p q f hf) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  have := LocallyOfFiniteType.jacobsonSpace r
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := tameCycles_surjective p a
  simp only [AddMonoidHom.comp_apply, tameMap_cycles, ZeroCycle.push_comp]

variable (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

/-- On a smooth curve the intrinsic tame relation is already supplied
by the identity test. -/
theorem curveEquiv_symm_mem_wild {a : CurveClasses c} (ha : a ∈ curveWild c) :
    (curveEquiv c).symm a ∈ wildSubgroup c := by
  obtain ⟨C, i, _, _, hi, he⟩ := fromTest_eq_comp c c (𝟙 X) (Category.id_comp c)
  rw [curveEquiv_symm, he, AddMonoidHom.comp_apply]
  exact curveWild_le_comap c C (curveWild_le_comap_curvePush c C.base i hi ha)

/-- Conversely the identity test detects every tame relation on a smooth curve. -/
theorem wildSubgroup_curve :
    wildSubgroup c = (curveWild c).comap (curveEquiv c).toAddEquiv.toAddMonoidHom := by
  apply le_antisymm
  · apply (wildSubgroup_le_iff c _).mpr
    intro C a ha
    have h : (curveEquiv c).toAddEquiv.toAddMonoidHom.comp (fromCurve c C) =
        curvePush C.base c C.inclusion C.inclusion_base := by
      have := totallyDisconnected_curveClasses c
      have := LocallyOfFiniteType.jacobsonSpace c
      apply curve_hom_ext C.base ((curveEquiv c).continuous.comp (continuous_fromCurve c C))
        (continuous_curvePush _ _ _ _)
      intro b
      change curveEquiv c (fromCurve c C (curveCycles C.base b)) = _
      rw [fromCurve_cycles, curveEquiv_cycles, curvePush_cycles]
    change ((curveEquiv c).toAddEquiv.toAddMonoidHom.comp (fromCurve c C)) a ∈ curveWild c
    rw [h]
    exact curveWild_le_comap_curvePush C.base c C.inclusion C.inclusion_base ha
  · intro a ha
    have he := curveEquiv_symm_mem_wild c (a := curveEquiv c a) ha
    rwa [ContinuousAddEquiv.symm_apply_apply] at he

end HigherDimensionalClassFieldTheory.Wiesend
