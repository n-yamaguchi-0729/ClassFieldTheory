/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.VerticalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePrincipal
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Invariance of vertical principal units under change of constants -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

attribute [local instance] IsVariety.toIsIntegral

section Fields

variable {k l : Type u} [Field k] [Field l] [Finite k] [Finite l]
    {T : Scheme.{u}}
    (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (d : T ⟶ Spec (.of l)) [IsCurve l d] [SmoothOfRelativeDimension 1 d]
    (i : Spec (.of k) ⟶ Spec (.of l)) (hi : c ≫ i = d)
    (e : CurveClasses c ≃ₜ+ CurveClasses d) (he : ∀ a, e (curveCycles c a) = curveCycles d a)

include hi he

/-- The same smooth completion detects ordinary units over either constant field. -/
theorem constantEquiv_mem_curveUnits (x : CurveClasses c) :
    e x ∈ curveUnits d ↔ x ∈ curveUnits c := by
  obtain ⟨C, b, j, _, _, _, _, hj, -⟩ := exists_smooth_curve_completion c
  have : IsFinite i := ZeroCycle.isFinite_fieldPoint (𝟙 _) i
  have : Smooth b := SmoothOfRelativeDimension.smooth 1 b
  have := isNormal_of_isRegular C (isRegular_of_smooth_over_field b)
  have hd := IsCurve.topologicalKrullDim_eq_one (f := b)
  have : IsCurve l (b ≫ i) := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hd }
  have : SmoothOfRelativeDimension 1 (b ≫ i) := smooth_curve_of_normal (k := l) (b ≫ i) hd
  have hj' : j ≫ b ≫ i = d := by rw [← Category.assoc, hj, hi]
  obtain ⟨t, ht⟩ := exists_constantEquiv b (b ≫ i) i rfl
  let z := C.genericExtensionMorphism (SeparableClosure C.functionField)
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    inferInstanceAs (T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  have : T2Space (CurveClasses (b ≫ i)) :=
    T2Space.of_injective_continuous (injective_curveArtin (b ≫ i) z)
      (continuous_curveArtin (b ≫ i) z)
  have eq : (curvePush d (b ≫ i) j hj').comp e.toAddEquiv.toAddMonoidHom =
      t.toAddEquiv.toAddMonoidHom.comp (curvePush c b j hj) := by
    apply curve_hom_ext c ((continuous_curvePush d (b ≫ i) j hj').comp e.continuous)
      (t.continuous.comp (continuous_curvePush c b j hj))
    intro a
    change curvePush d (b ≫ i) j hj' (e (curveCycles c a)) =
      t (curvePush c b j hj (curveCycles c a))
    rw [he, curvePush_cycles, curvePush_cycles, ht]
  rw [← curvePush_completion_ker c b j hj, ← curvePush_completion_ker d (b ≫ i) j hj',
    AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  have hx : curvePush d (b ≫ i) j hj' (e x) = t (curvePush c b j hj x) :=
    DFunLike.congr_fun eq x
  rw [hx, map_eq_zero_iff _ t.injective]

omit hi he in
private theorem maps_curveWild (f : CurveClasses c →+ CurveClasses d)
    (hf : Continuous f) (hc : ringChar l = ringChar k)
    (hm : ∀ a ∈ curveUnits c, f a ∈ curveUnits d) :
    curveWild c ≤ (curveWild d).comap f := by
  apply (curveWild_le_iff c _ ((isOpen_curveWild d).preimage hf)).mpr
  intro a ha
  obtain ⟨n, hn, hu⟩ := (curveWild_le_iff d _ (isOpen_curveWild d)).mp le_rfl
    _ (hm a ha)
  refine ⟨n, hc ▸ hn, ?_⟩
  rwa [AddSubgroup.mem_comap, map_nsmul]

/-- Recover depth one from depth zero and the residue characteristic. -/
theorem constantEquiv_mem_curveWild (x : CurveClasses c) :
    e x ∈ curveWild d ↔ x ∈ curveWild c := by
  let : Algebra l k := (Spec.preimage i).hom.toAlgebra
  have hc := Algebra.ringChar_eq l k
  have hm := constantEquiv_mem_curveUnits c d i hi e he
  have hf := maps_curveWild c d e.toAddEquiv.toAddMonoidHom e.continuous hc
    (fun a => (hm a).mpr)
  have hb := maps_curveWild d c e.symm.toAddEquiv.toAddMonoidHom e.symm.continuous hc.symm
    (fun a ha => (hm (e.symm a)).mp (by rwa [e.apply_symm_apply]))
  exact ⟨fun ha => by
    have hx : e.symm (e x) ∈ curveWild c := hb ha
    rwa [e.symm_apply_apply] at hx, fun ha => hf ha⟩

end Fields

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
