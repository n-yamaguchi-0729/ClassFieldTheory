/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveNormMap

/-! # Relations supplied by a finite map from a normal curve

Replacing the source by a finite cover only adds norms of the same
relations. A finite map of the ambient schemes carries the relations
to those of the composite curve with the very same ideal. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace Order RingMilnor

attribute [local instance] open_cycle_jacobson

variable {X Y T S : Scheme.{u}} [JacobsonSpace X] [IsIntegral T] [IsNoetherian T]
    (U : X.Opens) (I : X.IdealSheafData) (i : T ⟶ X) [IsFinite i]

/-- Principal cycles of the source restricted to the ambient open, with
congruences imposed by the ideal at every point over its complement. -/
def finiteCurveRelations : AddSubgroup (ZeroCycle U.toScheme) :=
  (openCongruences (i ⁻¹ᵁ U) (I.comap i)).map
    ((restrictCycle U).comp ((ZeroCycle.push i).comp (milnorOrderCycle T)))

theorem finiteCurveRelations_congr (j : T ⟶ X) [IsFinite j] (he : i = j) :
    finiteCurveRelations U I i = finiteCurveRelations U I j := by
  subst j
  rfl

theorem mem_finiteCurveRelations_iff (z : ZeroCycle U.toScheme) :
    z ∈ finiteCurveRelations U I i ↔
      ∃ a ∈ openCongruences (i ⁻¹ᵁ U) (I.comap i),
        restrictCycle U (ZeroCycle.push i (milnorOrderCycle T a)) = z := Iff.rfl

variable [JacobsonSpace Y]

theorem push_finiteCurveRelations (f : Y ⟶ X) [IsFinite f] (g : T ⟶ Y) [IsFinite g] :
    (finiteCurveRelations (f ⁻¹ᵁ U) (I.comap f) g).map (ZeroCycle.push (f ∣_ U)) =
      finiteCurveRelations U I (g ≫ f) := by
  rw [finiteCurveRelations, finiteCurveRelations, Scheme.IdealSheafData.comap_comp,
    AddSubgroup.map_map]
  congr 1
  ext a
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← restrictCycle_push, ZeroCycle.push_comp]
  rfl

variable [IsNormal T] [JacobsonSpace T] [IsIntegral S] [IsNoetherian S] [IsNormal S]
    (hdT : height (genericPoint T) = 1) (hdS : height (genericPoint S) = 1)
    (h : S ⟶ T) [IsFinite h] (hh : DenseRange h)

include hdT hdS hh in
theorem finiteCurveRelations_comp_le :
    finiteCurveRelations U I (h ≫ i) ≤ finiteCurveRelations U I i := by
  intro z hz
  rw [mem_finiteCurveRelations_iff, Scheme.IdealSheafData.comap_comp] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  rw [mem_finiteCurveRelations_iff]
  refine ⟨milnorCurveNorm h hh a,
    milnorCurveNorm_mem_openCongruences hdT hdS h hh (i ⁻¹ᵁ U) (I.comap i) a ha, ?_⟩
  rw [ZeroCycle.push_comp, AddMonoidHom.comp_apply,
    push_milnorOrderCycle_milnorCurveNorm hdT hdS h hh]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
