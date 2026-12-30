/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormImage

/-! # Norm formulas on the henselian curve models -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale Topology

namespace CurveModel

variable {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]
    (m : CurveModel T) (n : CurveModel Y) (f : T ⟶ Y) [IsFinite f]

/-- A divisor gives a class with henselian boundary coordinates. -/
def henselianCycles : ZeroCycle T →+ m.henselian :=
  m.cycles.codRestrict m.henselian m.cycles_mem_henselian

theorem dense_henselianCycles : DenseRange m.henselianCycles := by
  intro a
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ (m.cycles_dense a.val)
  rintro _ ⟨d, rfl⟩
  exact ⟨_, ⟨d, rfl⟩, rfl⟩

theorem henselianPush_cycles (a : ZeroCycle T) :
    let := n.jacobson
    m.henselianPush n f (m.henselianCycles a) = n.henselianCycles (ZeroCycle.push f a) := by
  intro
  exact Subtype.ext (m.finitePush_cycles n f a)

theorem henselianPush_vertical (v : closedPoints (Spec (.of (ULift.{u} ℤ))))
    (c : T ⟶ Spec (.of (PrimeField v))) [IsCurve (PrimeField v) c]
    [SmoothOfRelativeDimension 1 c] (d : Y ⟶ Spec (.of (PrimeField v)))
    [IsCurve (PrimeField v) d] [SmoothOfRelativeDimension 1 d] :
    (vertical v c).henselianPush (vertical v d) f =
      henselianCurvePush c d f (vertical_commutes v c d f) := by
  let h := vertical_commutes v c d f
  apply DFunLike.coe_injective
  refine (vertical v c).dense_henselianCycles.equalizer
    ((vertical v c).henselianPush (vertical v d) f).continuous
    (henselianCurvePush c d f h).continuous ?_
  funext x
  exact Subtype.ext (((vertical v c).finitePush_cycles (vertical v d) f x).trans
    (curvePush_cycles c d f h x).symm)

theorem henselianPush_horizontal (K : Type u) [Field K] [NumberField K]
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (j : Y ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : T ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))) :
    ⇑((horizontal L i).henselianPush (horizontal K j) f) =
      ⇑(Arithmetic.henselianNorm K L _ _ (Arithmetic.maps_places K L j i f hf)) := by
  let N := Arithmetic.henselianNorm K L _ _ (Arithmetic.maps_places K L j i f hf)
  have := (horizontal K j).jacobson
  refine (horizontal L i).dense_henselianCycles.equalizer
    ((horizontal L i).henselianPush (horizontal K j) f).continuous N.continuous ?_
  funext x
  exact Subtype.ext (((horizontal L i).finitePush_cycles (horizontal K j) f x).trans
    (congrArg Additive.ofMul (Arithmetic.push_cycles K L j i f hf x).symm))

end CurveModel

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
