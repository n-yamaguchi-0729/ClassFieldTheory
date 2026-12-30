/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameGeneric
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticTameData
public import Nyll.SchemeTheory.Morphisms.SmoothCurveBase

import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.Trdeg

/-! # Kerz–Schmidt 3.3(1). From absolute to relative tameness -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

attribute [local instance] IsVariety.toIsIntegral

private theorem dimension_pos_of_projection [IsIntegral Y] (i : Y ⟶ X)
    [Etale i] {R : Scheme.{u}} [IsIntegral R] [JacobsonSpace R]
    (g : Y ⟶ R) [Smooth g] (hd : topologicalKrullDim R = 1) :
    0 < topologicalKrullDim X := by
  by_contra! hx
  have hi := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero
    hx (i (genericPoint Y))
  have hy : genericPoint Y ∈ closedPoints Y :=
    i.preimage_closedPoints_subset_closedPoints (a := genericPoint Y) hi
  have : IsDominant g := ⟨g.isOpenMap.isOpen_range.dense (Set.range_nonempty g)⟩
  have hr : IsClosed ({g (genericPoint Y)} : Set R) :=
    g.closedPoints_subset_preimage_closedPoints hy
  rw [genericPoint_eq_of_isDominant g] at hr
  have he (r : R) : r = genericPoint R := (genericPoint_specializes r).mem_closed hr rfl
  have : Subsingleton R := ⟨fun a b => (he a).trans (he b).symm⟩
  exact zero_ne_one ((topologicalKrullDim_eq_zero_of_subsingleton (Y := R)).symm.trans hd)

/-- A zero-dimensional scheme cannot admit such an étale neighbourhood. -/
theorem TameOverCurve.dimension_pos (h : TameOverCurve D) : 0 < topologicalKrullDim X := by
  cases h with
  | vertical i d g _ =>
    have := LocallyOfFiniteType.jacobsonSpace d
    exact dimension_pos_of_projection i g (IsCurve.topologicalKrullDim_eq_one (f := d))
  | horizontal i _ hr g _ =>
    obtain ⟨K, _, _, j, _⟩ := hr
    have := Arithmetic.jacobson_spec_integers K
    have := LocallyOfFiniteType.jacobsonSpace j
    exact dimension_pos_of_projection i g (CurveModel.dimension_numberRing_open K j)

namespace CoveringData

variable {A : CoveringData p} [IsIntegral X]

/-- A tame covering datum admits a smooth projection to a curve on a
nonempty open, with the required relative inertia condition. The
positive dimension hypothesis excludes the spectrum of a finite field. -/
theorem IsTame.tameOverCurve (h : A.IsTame) (hd : 0 < topologicalKrullDim X) :
    TameOverCurve A.points.rule := by
  have := p.arithmetic_noetherian
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
    let b := specULiftZIsTerminal.from (Spec (.of k))
    have : LocallyOfFiniteType (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
    have := locallyOfFiniteType_of_comp c b
    obtain ⟨Y, B, i, d, g, _, _, _, _, _, _, _, _, _, -⟩ :=
      exists_smooth_curve_base (k := k) c hd
    apply TameOverCurve.vertical i d g
    intro t S N hN
    let C := t.C
    let a := C.inclusion ≫ i
    have hd' : topologicalKrullDim C.normalized = 1 :=
      IsCurve.topologicalKrullDim_eq_one (f := C.base)
    obtain ⟨m⟩ := exists_curveModel (a ≫ p) hd'
    have hN' : (A.points.rule.pull a).Fits N := by
      change ((A.points.rule.pull i).pull C.inclusion).Fits N at hN
      rwa [SplittingRule.pull_comp] at hN
    have hη : ∀ {E : Type u} [Field E] (e : Spec (.of E) ⟶ C.normalized)
        [IsDominant e] [IsPreimmersion e], IsPreimmersion (e ≫ a) := by
      intro E _ e _ _
      have := C.isBirational_normalize.preimmersion_comp e
      change IsPreimmersion (e ≫ (C.normalize ≫ C.ideal.subschemeι) ≫ i)
      rw [Category.assoc C.normalize, ← Category.assoc e C.normalize]
      infer_instance
    exact (h.test m a hη hN').boundary t.d t.j t.x
  · have := dominant_of_nonclosed_integer_image p _ hc
    obtain ⟨U, hx, ha, _⟩ := p.exists_smooth_arithmetic_open
    have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
    have : IsAffine U.toScheme := ha
    have := isIntegral_of_isOpenImmersion U.ι
    apply TameOverCurve.horizontal U.ι (𝟙 _) hasNumberModel_integer (U.ι ≫ p)
    intro C N hN
    apply TameCurveQuotient.tameStabilizer
    apply h.test C.model (C.inclusion ≫ U.ι) _ hN
    intro E _ e _ _
    have := C.isBirational_normalize.preimmersion_comp e
    rw [ClosedCurve.inclusion, Category.assoc C.normalize, ← Category.assoc e C.normalize]
    infer_instance

/-- The bounded or abelian tame theorem in every dimension. At a point
one uses the point condition directly, with no projection to a curve. -/
theorem IsTame.realization (h : A.IsTame) (hX : IsRegular X)
    (hb : A.IsBounded ∨ A.IsAbelian) (z : Spec (.of Ω) ⟶ X) :
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N := by
  by_cases hd : 0 < topologicalKrullDim X
  · exact A.realization hX (.inr (h.tameOverCurve hd)) hb z
  have := isNormal_of_isRegular X hX
  obtain ⟨N, hn⟩ := A.isDatum.effective_of_dimension_zero z (le_of_not_gt hd)
  have hr := (A.realizes_iff_fits N).mpr hn
  exact ⟨N, hr, fun M hm => A.unique M N hm hr⟩

end CoveringData

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
